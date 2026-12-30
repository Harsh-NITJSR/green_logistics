/*********************************************
 * OPL 22.2.0.0 Model
 * Author: HARSH
 * Creation Date: 28-Dec-2026 at 2:48:19 pm
 *********************************************/
// Mixed-fleet VRP with time windows (vehicles 1..nDiesel are diesel, the rest EV)
int n = ...;
int nDiesel = ...;
int nEV = ...;
int maxUsed = ...;
float shiftEnd = ...;
float capD = ...;   float capE = ...;
float fixD = ...;   float fixE = ...;
float kmD = ...;    float kmE = ...;     // Rs per km
float co2D = ...;   float co2E = ...;    // kg per km
float rangeEV = ...;

int nVeh = nDiesel + nEV;
range Cust = 1..n;
range Node = 0..n;
range Veh  = 1..nVeh;

tuple Order { int id; float lat; float lon; float kg; float ready; float due; float serv; }
{Order} Orders = ...;
tuple Arc { int i; int j; float km; float mins; }
{Arc} Arcs = ...;

float q[i in Node]     = sum(o in Orders: o.id == i) o.kg;
float ready[i in Node] = sum(o in Orders: o.id == i) o.ready;
float due[i in Node]   = sum(o in Orders: o.id == i) o.due;
float serv[i in Node]  = sum(o in Orders: o.id == i) o.serv;
float d[i in Node][j in Node] = sum(a in Arcs: a.i == i && a.j == j) a.km;
float t[i in Node][j in Node] = sum(a in Arcs: a.i == i && a.j == j) a.mins;

float cap[k in Veh] = (k <= nDiesel) ? capD : capE;
float fix[k in Veh] = (k <= nDiesel) ? fixD : fixE;
float cpk[k in Veh] = (k <= nDiesel) ? kmD  : kmE;
float cof[k in Veh] = (k <= nDiesel) ? co2D : co2E;

float maxCap = maxl(capD, capE);
float bigT = 2 * shiftEnd;
float bigL = 2 * maxCap;

execute { cplex.tilim = 3600; cplex.mipemphasis = 1; }   // 30 minutes

// warm start (used only for n = 50 and n = 100)
float startX[Node][Node][Veh];

execute {
  if (n == 50) {
    var r1 = new Array(0,19,30,26,40,7,29,4,37,10,9,43,22,5,36,32,14,50,21,23,0);
    for (var i1 = 0; i1 < r1.length - 1; i1++) startX[r1[i1]][r1[i1+1]][1] = 1;
    var r2 = new Array(0,47,12,25,13,41,38,39,2,34,16,3,46,28,42,1,31,11,20,48,45,33,35,8,49,15,24,17,44,6,18,27,0);
    for (var i2 = 0; i2 < r2.length - 1; i2++) startX[r2[i2]][r2[i2+1]][2] = 1;
  }
  if (n == 100) {
    var r1 = new Array(0,47,97,74,14,12,85,25,13,84,76,41,79,69,39,34,96,16,2,78,28,70,35,99,73,46,61,11,31,4,37,60,93,29,68,67,86,72,52,23,65,50,0);
    for (var i1 = 0; i1 < r1.length - 1; i1++) startX[r1[i1]][r1[i1+1]][1] = 1;
    var r2 = new Array(0,19,56,98,91,53,36,63,22,83,30,40,7,9,10,54,26,57,1,42,64,38,15,24,77,3,33,8,66,49,80,100,18,27,44,95,6,17,88,58,51,62,0);
    for (var i2 = 0; i2 < r2.length - 1; i2++) startX[r2[i2]][r2[i2+1]][2] = 1;
    var r3 = new Array(0,59,20,75,81,71,92,45,48,55,43,90,89,82,5,87,21,94,32,0);
    for (var i3 = 0; i3 < r3.length - 1; i3++) startX[r3[i3]][r3[i3+1]][3] = 1;
  }
}

dvar boolean x[Node][Node][Veh];
dvar boolean u[Veh];             // vehicle used or not
dvar float+ T[Cust];             // service start time
dvar float+ L[Cust];             // kg delivered on the route up to this customer

dexpr float dist[k in Veh] = sum(i in Node, j in Node) d[i][j] * x[i][j][k];
dexpr float startLoad[k in Veh] = sum(i in Node, j in Cust) q[j] * x[i][j][k];
dexpr float totalCO2 = sum(k in Veh) cof[k] * dist[k];

dexpr float fixedCost = sum(k in Veh) fix[k] * u[k];
dexpr float fuelCost  = sum(k in Veh) cpk[k] * dist[k];
dexpr float totalCost = fixedCost + fuelCost;

minimize totalCost;

subject to {
  forall(i in Node, k in Veh) x[i][i][k] == 0;

  forall(j in Cust)
    ctVisit: sum(i in Node, k in Veh) x[i][j][k] == 1;

  forall(h in Node, k in Veh)
    ctFlow: sum(i in Node) x[i][h][k] == sum(j in Node) x[h][j][k];

  forall(k in Veh) {
    ctDepot:    sum(j in Cust) x[0][j][k] == u[k];
    ctCapacity: startLoad[k] <= cap[k] * u[k];
  }

  forall(k in Veh: k > nDiesel)
    ctRange: dist[k] <= rangeEV * u[k];

  ctMaxVeh: sum(k in Veh) u[k] <= maxUsed;

  // symmetry breaking among identical vehicles
  forall(k in Veh: k < nVeh && k != nDiesel)
    u[k] >= u[k+1];

  forall(i in Cust) {
    T[i] >= ready[i];
    T[i] <= due[i];
    T[i] >= t[0][i];
    T[i] + serv[i] + t[i][0] <= shiftEnd + bigT * (1 - sum(k in Veh) x[i][0][k]);
    L[i] >= q[i];
    L[i] <= maxCap;
  }

  // time and load propagation (also removes subtours)
  forall(i in Cust, j in Cust: i != j) {
    T[j] >= T[i] + serv[i] + t[i][j] - bigT * (1 - sum(k in Veh) x[i][j][k]);
    L[j] >= L[i] + q[j] - bigL * (1 - sum(k in Veh) x[i][j][k]);
  }
}

execute {
  writeln("Total cost Rs = ", cplex.getObjValue());
  writeln("Fixed cost Rs = ", fixedCost);
  writeln("Fuel/energy cost Rs = ", fuelCost);
  writeln("Optimality gap % = ", 100 * cplex.getMIPRelativeGap());
  writeln("CO2 kg = ", totalCO2);
  for (var k in Veh) {
    if (u[k] > 0.5) {
      var type = "EV";
      if (k <= nDiesel) type = "Diesel";
      writeln("Vehicle ", k, " (", type, ") | start load ", startLoad[k],
              " kg | ", dist[k], " km");
      var i = 0;
      var route = "0";
      var done = 0;
      while (done == 0) {
        var next = 0;
        for (var j in Node) {
          if (x[i][j][k] > 0.5) next = j;
        }
        i = next;
        route = route + " -> " + i;
        if (i != 0) route = route + " (t=" + Math.round(T[i]) + ")";
        if (i == 0) done = 1;
      }
      writeln("  ", route);
    }
  }
}

// Export results for Power BI: paste at the very end of the .mod file
execute {
  var folder = "C:/Users/HARSH/OneDrive/Desktop/green_log/";
  var scenario = "Mixed";
  if (nEV == 0) scenario = "Diesel";

  var res = new IloOplOutputFile(folder + "Results.csv", true);   // true = append
  var rt  = new IloOplOutputFile(folder + "Routes.csv", true);

  var km = 0;
  var used = 0;
  for (var k in Veh) {
    if (u[k] > 0.5) {
      used = used + 1;
      var type = "EV";
      if (k <= nDiesel) type = "Diesel";
      var d_km = 0;
      var load = 0;
      for (var a in Node) {
        for (var b in Node) {
          if (x[a][b][k] > 0.5) {
            d_km = d_km + d[a][b];
            load = load + q[b];
          }
        }
      }
      km = km + d_km;

      var i = 0;
      var stop = 0;
      var done = 0;
      rt.writeln(n, ",", scenario, ",", k, ",", type, ",", stop, ",0,0,", load, ",", cap[k], ",", d_km);
      while (done == 0) {
        var next = 0;
        for (var j in Node) {
          if (x[i][j][k] > 0.5) next = j;
        }
        i = next;
        stop = stop + 1;
        var arrive = "";
        if (i != 0) arrive = T[i];
        rt.writeln(n, ",", scenario, ",", k, ",", type, ",", stop, ",", i, ",", arrive, ",", load, ",", cap[k], ",", d_km);
        if (i == 0) done = 1;
      }
    }
  }

  res.writeln(n, ",", scenario, ",", totalCost, ",", fixedCost, ",", fuelCost, ",", km, ",",
              totalCO2, ",", used, ",", 100 * cplex.getMIPRelativeGap());
  res.close();
  rt.close();
}

main {
  thisOplModel.generate();
  if (thisOplModel.n == 50 || thisOplModel.n == 100) {
    var vectors = new IloOplCplexVectors();
    vectors.attach(thisOplModel.x, thisOplModel.startX);
    vectors.setStart(cplex);
  }
  if (cplex.solve()) thisOplModel.postProcess();
  else writeln("No solution found");
}
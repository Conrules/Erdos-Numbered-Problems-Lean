import ErdosGraph3.TriangleInitial

/-!
# FortyFour, a 44-vertex graph for problem 1011

Start with graph 167095, counting from one, in the order-23
catalogue of Goedgebeur. The data are available at
https://houseofgraphs.org/data/kchromatic/5chromatic/tf_graphs_23v_5chrom.g6.gz
https://arxiv.org/abs/1707.07581

We used a search over families of independent sets meeting
four specified colours in every proper five-colouring of this
base. This search adapts a method of OpenAI Codex and Cinna
Davis from a different order in their seven-colour bound.
https://itsdavis.com/solved-conjectures/results/erdos-1011/

Vertices 23 through 42 have the following neighbourhoods in
the first 23 vertices, recorded as masks.
  1872330 581785 1087704 1203224 3544578
  3687435 6554530 6816163 108752 465472
  4522944 24725 75924 150548 2114597
  2229796 4202661 4260516 4268196 199172
Vertex 43 sees precisely vertices 23 through 42.

All following checks use the explicit graph only. An entry at
position j in row i means that vertices i and j are adjacent.
Rows are packed as blocks of 44 bits, starting at the low end.
-/

namespace Bounds1011.FortyFour
open Check

def row (v : ℕ) : ℕ :=
  (0x7ffff80000080000030a04800004120a4800004102a4800004020a5800002206248000020442580000024c148000001289480000006095800004503c080000071a408000001a8d0800006801a3800006403a28000038440b8000036160280000125c18800001098d88000008e099800001c91ca38260125c180607801a8500001ec1202400051830a04003288060154510c48a18170b8038440b00083a206240341545034028c813616020010ec02025419866801230701c41a1c05432808e01900260824c1438ee382040000382a044253e06010985801c8764032200017c102247fc001c914a000788128140a451071a40 >>> (44*v)) &&& 17592186044415

def full : ℕ := 8796093022207

def zeros : List ℕ :=
 [1872330, 3936650, 581785, 1087704, 1104024, 1203224, 1315778, 1349832, 1606027, 1609944,
  1622155, 1622169, 1626250, 1626264, 3298314, 3412866, 3544074, 3544578, 3670411, 3686539,
  3687435, 3690634, 3691530, 3937290, 5013954, 6554530, 6816163, 7078306, 43224, 59544,
  104656, 108752, 332736, 334528, 364992, 366784, 465472, 565464, 565641, 565704,
  1185880, 1317568, 1445962, 1446466, 1448008, 1448512, 1448968, 1449472, 1590297, 1594392,
  2491938, 2637987, 2638883, 4301248, 4457410, 4522912, 4522944, 4555200, 4727201, 4751747,
  4759937, 4760000, 24725, 24741, 26772, 75924, 150548, 202832, 549025, 2113701,
  2114597, 2229796, 2245666, 2245668, 2884642, 4202661, 4260516, 4268196, 4268448, 6291621,
  6292132, 17429, 68228, 134660, 197156, 198676, 199172, 459296]

set_option maxHeartbeats 100000000
set_option maxRecDepth 18000

theorem small : (zeros.all fun z => z ≤ full) = true := by decide +kernel

theorem start : initial row zeros 23 0 0 = true := by decide +kernel

#print axioms start
end Bounds1011.FortyFour

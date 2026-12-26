import ErdosGraph3.RadoChain

/-!
# Finite upper bounds for Erdős 112

The j-th entry is an upper bound on the order of a digraph with no
transitive triangle and independence number at most j. Entries are
packed in six decimal digits, least significant first. The proof
checks the entire table, including the initial values.

For comparison, Ihringer, Rajendraprasad and Weinert prove the finite
bound n^2 - n + 3 and the asymptotic order n^2 / log n. Orden's
December 2026 preprint gives n^2 - n + 1 for n >= 6 conditional on two
finite computations (aiXiv 2612.07693). We use neither computation.
The finite improvements here concern the explicit upper bounds.
-/

namespace Bounds112

private def digits : ℕ :=
  055627055195054763054333053904053479053054052632052211051791051374050958050542050129049719049310048902048497048092047689047288046891046493046097045702045309044918044530044143043757043373042991042610042232041855041481041106040733040364039994039628039263038898038538038178037818037462037106036754036402036052035702035354035011034668034326033988033648033311032977032644032312031983031654031325031002030680030357030039029722029405029091028779028465028155027849027542027237026935026633026334026038025743025447025155024865024574024286024002023716023433023154022875022597022322022048021775021505021237020969020703020439020177019917019659019400019147018893018640018390018142017894017648017405017163016923016684016448016213015979015749015517015290015065014838014615014395014173013955013741013525013312013100012890012681012476012271012067011867011667011468011273011080010886010695010508010317010132009949009765009584009407009227009051008878008706008534008365008198008031007868007706007545007386007230007072006918006768006616006468006321006175006030005889005749005610005474005339005204005072004943004814004686004563004437004315004197004078003961003847003733003621003512003404003296003192003089002986002887002790002693002599002507002415002324002239002150002066001983001902001822001745001669001594001522001451001381001314001248001183001120001060001000000943000889000834000780000731000682000634000589000545000502000462000423000386000350000317000284000255000226000198000173000150000128000107000089000073000057000044000032000023000014000008000003000000

def table (j : ℕ) : ℕ := (digits / 10^(6*j)) % 1000000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem check_table : runTable table 255 = true := by decide +kernel

theorem table_ceiling {j : ℕ} (h : j ≤ 255) : Ceiling j (table j) :=
  run_sound check_table j h

theorem table_upper {j : ℕ} (h : j ≤ 255) :
    dirRamsey3 (j+1) ≤ table j + 1 := Ceiling.ramsey (table_ceiling h)

theorem upper3 : dirRamsey3 3 ≤ 9 := by
  exact (table_upper (j := 2) (by decide)).trans (by decide +kernel)

theorem upper4 : dirRamsey3 4 ≤ 15 := by
  exact (table_upper (j := 3) (by decide)).trans (by decide +kernel)

theorem upper10 : dirRamsey3 10 ≤ 90 := by
  exact (table_upper (j := 9) (by decide)).trans (by decide +kernel)

theorem upper11 : dirRamsey3 11 ≤ 108 := by
  exact (table_upper (j := 10) (by decide)).trans (by decide +kernel)

theorem upper12 : dirRamsey3 12 ≤ 129 := by
  exact (table_upper (j := 11) (by decide)).trans (by decide +kernel)

theorem upper13 : dirRamsey3 13 ≤ 151 := by
  exact (table_upper (j := 12) (by decide)).trans (by decide +kernel)

theorem upper14 : dirRamsey3 14 ≤ 174 := by
  exact (table_upper (j := 13) (by decide)).trans (by decide +kernel)

theorem upper15 : dirRamsey3 15 ≤ 199 := by
  exact (table_upper (j := 14) (by decide)).trans (by decide +kernel)

theorem upper16 : dirRamsey3 16 ≤ 227 := by
  exact (table_upper (j := 15) (by decide)).trans (by decide +kernel)

theorem upper17 : dirRamsey3 17 ≤ 256 := by
  exact (table_upper (j := 16) (by decide)).trans (by decide +kernel)

theorem upper18 : dirRamsey3 18 ≤ 285 := by
  exact (table_upper (j := 17) (by decide)).trans (by decide +kernel)

theorem upper19 : dirRamsey3 19 ≤ 318 := by
  exact (table_upper (j := 18) (by decide)).trans (by decide +kernel)

theorem upper20 : dirRamsey3 20 ≤ 351 := by
  exact (table_upper (j := 19) (by decide)).trans (by decide +kernel)

theorem upper25 : dirRamsey3 25 ≤ 546 := by
  exact (table_upper (j := 24) (by decide)).trans (by decide +kernel)

theorem upper30 : dirRamsey3 30 ≤ 781 := by
  exact (table_upper (j := 29) (by decide)).trans (by decide +kernel)

theorem upper32 : dirRamsey3 32 ≤ 890 := by
  exact (table_upper (j := 31) (by decide)).trans (by decide +kernel)

theorem upper40 : dirRamsey3 40 ≤ 1382 := by
  exact (table_upper (j := 39) (by decide)).trans (by decide +kernel)

theorem upper50 : dirRamsey3 50 ≤ 2151 := by
  exact (table_upper (j := 49) (by decide)).trans (by decide +kernel)

theorem upper64 : dirRamsey3 64 ≤ 3513 := by
  exact (table_upper (j := 63) (by decide)).trans (by decide +kernel)

theorem upper75 : dirRamsey3 75 ≤ 4815 := by
  exact (table_upper (j := 74) (by decide)).trans (by decide +kernel)

theorem upper100 : dirRamsey3 100 ≤ 8535 := by
  exact (table_upper (j := 99) (by decide)).trans (by decide +kernel)

theorem upper128 : dirRamsey3 128 ≤ 13956 := by
  exact (table_upper (j := 127) (by decide)).trans (by decide +kernel)

theorem upper150 : dirRamsey3 150 ≤ 19148 := by
  exact (table_upper (j := 149) (by decide)).trans (by decide +kernel)

theorem upper200 : dirRamsey3 200 ≤ 33989 := by
  exact (table_upper (j := 199) (by decide)).trans (by decide +kernel)

theorem upper250 : dirRamsey3 250 ≤ 53055 := by
  exact (table_upper (j := 249) (by decide)).trans (by decide +kernel)

theorem upper256 : dirRamsey3 256 ≤ 55628 := by
  exact (table_upper (j := 255) (by decide)).trans (by decide +kernel)

#print axioms table_upper
#print axioms upper10
#print axioms upper100
end Bounds112

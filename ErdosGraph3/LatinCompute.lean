import ErdosGraph3.LatinShort
import ErdosGraph3.LatinLong
import ErdosGraph3.LatinRectangle

/-!
# Every Latin square of order eight has a rainbow two-by-four rectangle

The statement uses only the two injectivity requirements of a Latin
square. It does not need a symmetric square, nor a prescribed diagonal.
-/

namespace Bounds811.Latin

theorem rainbow {L : I → I → I} (h : Square L) :
    ∃ i j, i ≠ j ∧ ∃ f, Rectangle L i j f :=
  from_tables Short.all_rows Long.all_rows Short.no_extension Long.no_extension h

#print axioms rainbow
end Bounds811.Latin

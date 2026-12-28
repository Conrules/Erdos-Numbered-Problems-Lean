import ErdosGraph3.CubeFlagsForms

/-!
# An integer certificate at density three quarters

The seven weighted rows certify the line 144q ≥ 264p − 171.
The nonnegative table stores the slack shifted by a constant.
The second verification covers every labeling of the twelve
edges of the three-cube. Both checks use kernel reduction.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Flags

namespace Corner

def factors : Factors :=
  [(19,fun a b c d => if !a then
      (if b then if c then if d then -1 else 0 else 0 else if c then if d then 2 else 0 else 3) else 0),
   (11,fun a b c d => if !a then
      (if b then if c then 0 else if d then -3 else -1 else if c then if d then 2 else 1 else 0) else 0),
   (21,fun a b c d => if a then
      (if b then if c then if d then 1 else -1 else 0 else if c then 0 else if d then 0 else 3) else 0),
   (14,fun a b c d => if a then
      (if b then if c then if d then 0 else -1 else if d then 1 else 0 else if c then if d then 0 else 1 else if d then 0 else 2) else 0),
   (33,fun a b c _d => if a then
      (if b then if c then 0 else -1 else if c then 1 else 0) else 0),
   (20,fun a b c d => if a then
      (if b then if c then 0 else if d then -2 else -1 else if c then if d then 2 else 1 else 0) else 0),
   (30,fun a b c d => if a then
      (if b then if c then if d then -1 else 0 else if d then 0 else -1 else if c then if d then 1 else 2 else 0) else 0)]

def table : Test := fun a b c d e f g =>
  if a then
    if b then
      if c then
        if d then
          if e then if f then 676 else 664 else if f then 664 else if g then 634 else 508
        else
          if e then if f then if g then 676 else 420 else 504 else if f then 504 else if g then 490 else 672
      else
        if d then
          if e then if f then if g then 664 else 504 else if g then 220 else 284 else if f then if g then 716 else 652 else if g then 490 else 462
        else
          if e then if f then if g then 664 else 504 else if g then 284 else 220 else if f then if g then 652 else 716 else if g then 490 else 462
    else
      if c then
        if d then
          if e then if f then if g then 664 else 504 else if g then 716 else 652 else if f then if g then 220 else 284 else if g then 490 else 462
        else
          if e then if f then if g then 664 else 504 else if g then 652 else 716 else if f then if g then 284 else 220 else if g then 490 else 462
      else
        if d then
          if e then if f then if g then 634 else 490 else 490 else 490
        else
          if e then if f then if g then 508 else 672 else 462 else if f then 462 else if g then 490 else 0
  else
    if b then
      if c then
        if d then
          if e then if f then if g then 980 else 1018 else if g then 1056 else 1018 else if f then if g then 1056 else 1018 else 1132
        else
          1018
      else
        if d then
          if e then if f then if g then 1056 else 1018 else if g then 799 else 963 else if f then if g then 1150 else 1073 else 904
        else
          if e then if f then 1018 else if g then 963 else 996 else if f then if g then 1073 else 1040 else 1018
    else
      if c then
        if d then
          if e then if f then if g then 1056 else 1018 else if g then 1150 else 1073 else if f then if g then 799 else 963 else 904
        else
          if e then if f then 1018 else if g then 1073 else 1040 else if f then if g then 963 else 996 else 1018
      else
        if e then if f then if g then 1132 else 1018 else if g then 904 else 1018 else if f then if g then 904 else 1018 else 676

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
theorem represents : Represents table 676 144 264 171 factors := by
  unfold Represents
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
theorem valid : Valid table 676 := by
  unfold Valid
  decide +kernel

end Corner

end Flags

#print axioms Flags.Corner.represents
#print axioms Flags.Corner.valid
end Bounds86

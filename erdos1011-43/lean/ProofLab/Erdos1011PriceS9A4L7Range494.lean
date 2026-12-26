import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range494Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range494Table : List Erdos1011PriceWitness := [
  ⟨494, 2, 4, 2, 34⟩,
  ⟨494, 4, 4, 4, 34⟩,
  ⟨494, 8, 4, 2, 34⟩,
  ⟨494, 10, 4, 4, 54⟩,
  ⟨494, 32, 4, 2, 34⟩,
  ⟨494, 34, 4, 4, 54⟩,
  ⟨494, 36, 4, 4, 56⟩,
  ⟨494, 40, 4, 4, 56⟩,
  ⟨494, 42, 4, 4, 70⟩,
  ⟨494, 64, 4, 2, 34⟩,
  ⟨494, 66, 4, 4, 56⟩,
  ⟨494, 68, 4, 4, 56⟩,
  ⟨494, 72, 4, 4, 54⟩,
  ⟨494, 74, 4, 4, 70⟩,
  ⟨494, 128, 4, 4, 34⟩,
  ⟨494, 130, 4, 4, 56⟩,
  ⟨494, 132, 3, 6, 53⟩,
  ⟨494, 136, 4, 4, 56⟩,
  ⟨494, 138, 3, 6, 68⟩,
  ⟨494, 160, 4, 4, 56⟩,
  ⟨494, 162, 3, 6, 68⟩,
  ⟨494, 164, 3, 6, 66⟩,
  ⟨494, 168, 3, 6, 70⟩,
  ⟨494, 170, 3, 6, 77⟩,
  ⟨494, 192, 4, 4, 56⟩,
  ⟨494, 194, 3, 6, 70⟩,
  ⟨494, 196, 3, 6, 66⟩,
  ⟨494, 200, 3, 6, 68⟩,
  ⟨494, 202, 3, 6, 77⟩,
  ⟨494, 256, 4, 4, 34⟩,
  ⟨494, 258, 4, 4, 56⟩,
  ⟨494, 260, 3, 6, 53⟩,
  ⟨494, 264, 4, 4, 56⟩,
  ⟨494, 266, 3, 6, 68⟩,
  ⟨494, 288, 4, 4, 56⟩,
  ⟨494, 290, 3, 6, 68⟩,
  ⟨494, 292, 3, 6, 66⟩,
  ⟨494, 296, 3, 6, 70⟩,
  ⟨494, 298, 3, 6, 77⟩,
  ⟨494, 320, 4, 4, 56⟩,
  ⟨494, 322, 3, 6, 70⟩,
  ⟨494, 324, 3, 6, 66⟩,
  ⟨494, 328, 3, 6, 68⟩,
  ⟨494, 330, 3, 6, 77⟩,
  ⟨494, 384, 3, 6, 53⟩,
  ⟨494, 386, 2, 6, 66⟩,
  ⟨494, 388, 2, 8, 60⟩,
  ⟨494, 392, 2, 6, 66⟩,
  ⟨494, 394, 2, 6, 72⟩,
  ⟨494, 416, 2, 6, 64⟩,
  ⟨494, 418, 2, 6, 70⟩,
  ⟨494, 420, 2, 8, 64⟩,
  ⟨494, 424, 2, 8, 72⟩,
  ⟨494, 448, 2, 6, 64⟩,
  ⟨494, 450, 2, 8, 72⟩,
  ⟨494, 452, 2, 8, 64⟩,
  ⟨494, 456, 2, 6, 70⟩]

theorem erdos1011PriceS9A4L7Range494Keys : erdos1011PriceS9A4L7Range494Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range494Domain 494 1 := by decide +kernel

theorem erdos1011PriceS9A4L7Range494Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range494Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range494 {R J : Nat}
    (hR : 494 ≤ R ∧ R < 495) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range494Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range494Keys erdos1011PriceS9A4L7Range494Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range494

import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range495Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range495Table : List Erdos1011PriceWitness := [
  ⟨495, 1, 3, 3, 30⟩,
  ⟨495, 2, 3, 3, 30⟩,
  ⟨495, 4, 3, 3, 30⟩,
  ⟨495, 5, 3, 5, 51⟩,
  ⟨495, 8, 3, 1, 29⟩,
  ⟨495, 9, 3, 3, 49⟩,
  ⟨495, 10, 3, 3, 49⟩,
  ⟨495, 32, 3, 1, 29⟩,
  ⟨495, 33, 3, 3, 49⟩,
  ⟨495, 34, 3, 3, 49⟩,
  ⟨495, 36, 3, 3, 49⟩,
  ⟨495, 37, 3, 5, 66⟩,
  ⟨495, 40, 3, 3, 49⟩,
  ⟨495, 41, 3, 4, 66⟩,
  ⟨495, 42, 3, 4, 66⟩,
  ⟨495, 64, 3, 3, 30⟩,
  ⟨495, 66, 3, 5, 51⟩,
  ⟨495, 68, 3, 5, 51⟩,
  ⟨495, 72, 3, 3, 49⟩,
  ⟨495, 74, 3, 5, 66⟩,
  ⟨495, 128, 3, 3, 30⟩,
  ⟨495, 129, 3, 5, 51⟩,
  ⟨495, 130, 3, 5, 51⟩,
  ⟨495, 132, 3, 5, 51⟩,
  ⟨495, 133, 2, 6, 64⟩,
  ⟨495, 136, 3, 3, 49⟩,
  ⟨495, 137, 3, 5, 66⟩,
  ⟨495, 138, 3, 5, 66⟩,
  ⟨495, 160, 3, 3, 49⟩,
  ⟨495, 161, 3, 5, 66⟩,
  ⟨495, 162, 3, 5, 66⟩,
  ⟨495, 164, 2, 6, 66⟩,
  ⟨495, 165, 2, 6, 74⟩,
  ⟨495, 168, 3, 5, 66⟩,
  ⟨495, 169, 3, 6, 78⟩,
  ⟨495, 170, 3, 6, 78⟩,
  ⟨495, 192, 3, 5, 51⟩,
  ⟨495, 194, 2, 6, 64⟩,
  ⟨495, 196, 2, 6, 60⟩,
  ⟨495, 200, 2, 6, 66⟩,
  ⟨495, 202, 2, 6, 74⟩,
  ⟨495, 256, 3, 3, 30⟩,
  ⟨495, 257, 3, 5, 51⟩,
  ⟨495, 258, 3, 5, 51⟩,
  ⟨495, 260, 3, 5, 51⟩,
  ⟨495, 261, 2, 6, 64⟩,
  ⟨495, 264, 3, 3, 49⟩,
  ⟨495, 265, 3, 5, 66⟩,
  ⟨495, 266, 3, 5, 66⟩,
  ⟨495, 288, 3, 3, 49⟩,
  ⟨495, 289, 3, 5, 66⟩,
  ⟨495, 290, 3, 5, 66⟩,
  ⟨495, 292, 2, 6, 66⟩,
  ⟨495, 293, 2, 6, 74⟩,
  ⟨495, 296, 3, 5, 66⟩,
  ⟨495, 297, 3, 6, 78⟩,
  ⟨495, 298, 3, 6, 78⟩,
  ⟨495, 320, 3, 5, 51⟩,
  ⟨495, 322, 2, 6, 64⟩,
  ⟨495, 324, 2, 6, 60⟩,
  ⟨495, 328, 2, 6, 66⟩,
  ⟨495, 330, 2, 6, 74⟩,
  ⟨495, 384, 2, 6, 50⟩,
  ⟨495, 385, 2, 6, 60⟩,
  ⟨495, 386, 2, 6, 60⟩,
  ⟨495, 388, 2, 6, 58⟩,
  ⟨495, 389, 2, 8, 70⟩,
  ⟨495, 392, 2, 6, 62⟩,
  ⟨495, 393, 2, 6, 70⟩,
  ⟨495, 394, 2, 6, 70⟩,
  ⟨495, 416, 2, 6, 62⟩,
  ⟨495, 417, 2, 6, 70⟩,
  ⟨495, 418, 2, 6, 70⟩,
  ⟨495, 420, 2, 6, 68⟩,
  ⟨495, 424, 2, 6, 72⟩,
  ⟨495, 448, 2, 6, 58⟩,
  ⟨495, 450, 2, 8, 70⟩,
  ⟨495, 452, 2, 8, 68⟩,
  ⟨495, 456, 2, 6, 68⟩]

theorem erdos1011PriceS9A4L7Range495Keys : erdos1011PriceS9A4L7Range495Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range495Domain 495 1 := by decide +kernel

theorem erdos1011PriceS9A4L7Range495Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range495Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range495 {R J : Nat}
    (hR : 495 ≤ R ∧ R < 496) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range495Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range495Keys erdos1011PriceS9A4L7Range495Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range495

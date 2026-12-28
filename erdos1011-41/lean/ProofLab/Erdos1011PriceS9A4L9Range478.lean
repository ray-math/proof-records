import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range478Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range478Table : List Erdos1011PriceWitness := [
  ⟨478, 2, 4, 2, 34⟩,
  ⟨478, 4, 4, 4, 34⟩,
  ⟨478, 8, 4, 4, 34⟩,
  ⟨478, 10, 4, 4, 56⟩,
  ⟨478, 16, 4, 2, 34⟩,
  ⟨478, 18, 4, 4, 54⟩,
  ⟨478, 20, 4, 4, 56⟩,
  ⟨478, 64, 4, 2, 34⟩,
  ⟨478, 66, 4, 4, 54⟩,
  ⟨478, 68, 4, 4, 56⟩,
  ⟨478, 72, 4, 4, 56⟩,
  ⟨478, 74, 3, 6, 68⟩,
  ⟨478, 80, 4, 4, 56⟩,
  ⟨478, 82, 4, 4, 70⟩,
  ⟨478, 84, 3, 6, 70⟩,
  ⟨478, 128, 4, 4, 34⟩,
  ⟨478, 130, 3, 5, 55⟩,
  ⟨478, 132, 3, 6, 53⟩,
  ⟨478, 136, 3, 6, 53⟩,
  ⟨478, 138, 3, 6, 66⟩,
  ⟨478, 144, 3, 5, 55⟩,
  ⟨478, 146, 3, 6, 66⟩,
  ⟨478, 148, 3, 6, 66⟩,
  ⟨478, 256, 4, 2, 34⟩,
  ⟨478, 258, 4, 4, 56⟩,
  ⟨478, 260, 4, 4, 56⟩,
  ⟨478, 264, 4, 4, 56⟩,
  ⟨478, 266, 3, 6, 70⟩,
  ⟨478, 272, 4, 4, 54⟩,
  ⟨478, 274, 4, 4, 70⟩,
  ⟨478, 276, 3, 6, 68⟩,
  ⟨478, 320, 4, 4, 54⟩,
  ⟨478, 322, 4, 4, 70⟩,
  ⟨478, 324, 3, 6, 68⟩,
  ⟨478, 328, 3, 6, 68⟩,
  ⟨478, 330, 3, 6, 77⟩,
  ⟨478, 336, 4, 4, 70⟩,
  ⟨478, 338, 4, 6, 80⟩,
  ⟨478, 340, 3, 6, 77⟩]

theorem erdos1011PriceS9A4L9Range478Keys : erdos1011PriceS9A4L9Range478Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range478Domain 478 1 := by decide +kernel

theorem erdos1011PriceS9A4L9Range478Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range478Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range478 {R J : Nat}
    (hR : 478 ≤ R ∧ R < 479) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range478Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range478Keys erdos1011PriceS9A4L9Range478Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range478

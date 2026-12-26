import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range478Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range478Table : List Erdos1011PriceWitness := [
  ⟨478, 2, 4, 2, 38⟩,
  ⟨478, 4, 4, 4, 38⟩,
  ⟨478, 8, 4, 4, 38⟩,
  ⟨478, 10, 4, 4, 60⟩,
  ⟨478, 16, 4, 2, 38⟩,
  ⟨478, 18, 4, 4, 60⟩,
  ⟨478, 20, 4, 4, 60⟩,
  ⟨478, 64, 4, 4, 38⟩,
  ⟨478, 66, 4, 4, 60⟩,
  ⟨478, 68, 4, 6, 60⟩,
  ⟨478, 72, 4, 6, 60⟩,
  ⟨478, 74, 4, 6, 76⟩,
  ⟨478, 80, 4, 4, 60⟩,
  ⟨478, 82, 4, 6, 76⟩,
  ⟨478, 84, 4, 6, 76⟩,
  ⟨478, 128, 4, 4, 38⟩,
  ⟨478, 130, 4, 4, 60⟩,
  ⟨478, 132, 4, 6, 60⟩,
  ⟨478, 136, 4, 6, 60⟩,
  ⟨478, 138, 4, 6, 76⟩,
  ⟨478, 144, 4, 4, 60⟩,
  ⟨478, 146, 4, 6, 76⟩,
  ⟨478, 148, 4, 6, 76⟩,
  ⟨478, 192, 4, 6, 60⟩,
  ⟨478, 194, 4, 6, 76⟩,
  ⟨478, 196, 3, 8, 76⟩,
  ⟨478, 200, 3, 8, 76⟩,
  ⟨478, 202, 3, 8, 85⟩,
  ⟨478, 208, 4, 6, 76⟩,
  ⟨478, 210, 4, 8, 88⟩,
  ⟨478, 212, 3, 8, 85⟩,
  ⟨478, 256, 4, 4, 38⟩,
  ⟨478, 258, 4, 4, 60⟩,
  ⟨478, 260, 4, 6, 60⟩,
  ⟨478, 264, 4, 6, 60⟩,
  ⟨478, 266, 4, 6, 76⟩,
  ⟨478, 272, 4, 4, 60⟩,
  ⟨478, 274, 4, 6, 76⟩,
  ⟨478, 276, 4, 6, 76⟩,
  ⟨478, 320, 4, 6, 60⟩,
  ⟨478, 322, 4, 6, 76⟩,
  ⟨478, 324, 3, 8, 76⟩,
  ⟨478, 328, 3, 8, 76⟩,
  ⟨478, 330, 3, 8, 85⟩,
  ⟨478, 336, 4, 6, 76⟩,
  ⟨478, 338, 4, 8, 88⟩,
  ⟨478, 340, 3, 8, 85⟩,
  ⟨478, 384, 4, 6, 60⟩,
  ⟨478, 386, 4, 6, 76⟩,
  ⟨478, 388, 3, 8, 76⟩,
  ⟨478, 392, 3, 8, 76⟩,
  ⟨478, 394, 3, 8, 85⟩,
  ⟨478, 400, 4, 6, 76⟩,
  ⟨478, 402, 4, 8, 88⟩,
  ⟨478, 404, 3, 8, 85⟩,
  ⟨478, 448, 3, 8, 74⟩,
  ⟨478, 450, 2, 8, 80⟩,
  ⟨478, 452, 2, 10, 80⟩,
  ⟨478, 456, 2, 10, 80⟩,
  ⟨478, 458, 0, 10, 82⟩,
  ⟨478, 464, 2, 8, 80⟩,
  ⟨478, 466, 0, 10, 82⟩,
  ⟨478, 468, 0, 10, 82⟩]

theorem erdos1011PriceS9A5L5Range478Keys : erdos1011PriceS9A5L5Range478Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range478Domain 478 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range478Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range478Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range478 {R J : Nat}
    (hR : 478 ≤ R ∧ R < 479) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range478Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range478Keys erdos1011PriceS9A5L5Range478Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range478

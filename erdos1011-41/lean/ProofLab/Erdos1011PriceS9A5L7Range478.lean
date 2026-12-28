import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range478Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range478Table : List Erdos1011PriceWitness := [
  ⟨478, 2, 4, 2, 36⟩,
  ⟨478, 4, 4, 4, 36⟩,
  ⟨478, 8, 4, 4, 36⟩,
  ⟨478, 10, 4, 4, 58⟩,
  ⟨478, 16, 4, 2, 36⟩,
  ⟨478, 18, 4, 4, 56⟩,
  ⟨478, 20, 4, 4, 58⟩,
  ⟨478, 64, 4, 0, 34⟩,
  ⟨478, 66, 4, 2, 56⟩,
  ⟨478, 68, 4, 4, 56⟩,
  ⟨478, 72, 4, 4, 56⟩,
  ⟨478, 74, 4, 4, 72⟩,
  ⟨478, 80, 4, 2, 56⟩,
  ⟨478, 82, 4, 4, 70⟩,
  ⟨478, 84, 4, 4, 72⟩,
  ⟨478, 128, 4, 4, 36⟩,
  ⟨478, 130, 4, 4, 58⟩,
  ⟨478, 132, 4, 6, 58⟩,
  ⟨478, 136, 4, 6, 58⟩,
  ⟨478, 138, 3, 7, 72⟩,
  ⟨478, 144, 4, 4, 58⟩,
  ⟨478, 146, 4, 6, 72⟩,
  ⟨478, 148, 3, 7, 72⟩,
  ⟨478, 192, 4, 4, 56⟩,
  ⟨478, 194, 4, 4, 72⟩,
  ⟨478, 196, 3, 6, 71⟩,
  ⟨478, 200, 3, 6, 71⟩,
  ⟨478, 202, 3, 7, 80⟩,
  ⟨478, 208, 4, 4, 72⟩,
  ⟨478, 210, 4, 6, 80⟩,
  ⟨478, 212, 3, 7, 80⟩,
  ⟨478, 256, 4, 4, 36⟩,
  ⟨478, 258, 4, 4, 58⟩,
  ⟨478, 260, 4, 6, 58⟩,
  ⟨478, 264, 4, 6, 58⟩,
  ⟨478, 266, 3, 7, 72⟩,
  ⟨478, 272, 4, 4, 58⟩,
  ⟨478, 274, 4, 6, 72⟩,
  ⟨478, 276, 3, 7, 72⟩,
  ⟨478, 320, 4, 4, 56⟩,
  ⟨478, 322, 4, 4, 72⟩,
  ⟨478, 324, 3, 6, 71⟩,
  ⟨478, 328, 3, 6, 71⟩,
  ⟨478, 330, 3, 7, 80⟩,
  ⟨478, 336, 4, 4, 72⟩,
  ⟨478, 338, 4, 6, 80⟩,
  ⟨478, 340, 3, 7, 80⟩,
  ⟨478, 384, 3, 7, 57⟩,
  ⟨478, 386, 2, 8, 68⟩,
  ⟨478, 388, 2, 8, 64⟩,
  ⟨478, 392, 2, 8, 64⟩,
  ⟨478, 394, 2, 8, 72⟩,
  ⟨478, 400, 2, 8, 68⟩,
  ⟨478, 402, 2, 8, 72⟩,
  ⟨478, 404, 2, 8, 72⟩,
  ⟨478, 448, 3, 6, 70⟩,
  ⟨478, 450, 2, 8, 76⟩,
  ⟨478, 452, 2, 8, 72⟩,
  ⟨478, 456, 2, 8, 72⟩,
  ⟨478, 458, 2, 8, 78⟩,
  ⟨478, 464, 2, 8, 76⟩,
  ⟨478, 466, 2, 8, 78⟩,
  ⟨478, 468, 2, 8, 78⟩]

theorem erdos1011PriceS9A5L7Range478Keys : erdos1011PriceS9A5L7Range478Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range478Domain 478 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range478Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range478Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range478 {R J : Nat}
    (hR : 478 ≤ R ∧ R < 479) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range478Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range478Keys erdos1011PriceS9A5L7Range478Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range478

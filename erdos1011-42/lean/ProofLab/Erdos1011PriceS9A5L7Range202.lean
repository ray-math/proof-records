import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range202Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range202Table : List Erdos1011PriceWitness := [
  ⟨202, 2, 8, 6, 34⟩,
  ⟨202, 8, 8, 6, 36⟩,
  ⟨202, 10, 8, 6, 52⟩,
  ⟨202, 64, 8, 6, 36⟩,
  ⟨202, 66, 8, 6, 52⟩,
  ⟨202, 72, 8, 6, 52⟩,
  ⟨202, 74, 8, 8, 52⟩,
  ⟨202, 128, 6, 10, 32⟩,
  ⟨202, 130, 6, 8, 48⟩,
  ⟨202, 136, 6, 10, 46⟩,
  ⟨202, 138, 6, 10, 50⟩,
  ⟨202, 192, 6, 10, 46⟩,
  ⟨202, 194, 6, 10, 50⟩,
  ⟨202, 200, 4, 10, 46⟩,
  ⟨202, 202, 0, 10, 40⟩,
  ⟨203, 1, 6, 8, 38⟩,
  ⟨203, 2, 8, 6, 38⟩,
  ⟨203, 8, 8, 4, 38⟩,
  ⟨203, 9, 6, 8, 58⟩,
  ⟨203, 10, 6, 6, 60⟩,
  ⟨203, 64, 6, 6, 40⟩,
  ⟨203, 66, 6, 6, 60⟩,
  ⟨203, 72, 6, 6, 58⟩,
  ⟨203, 74, 6, 8, 68⟩,
  ⟨203, 128, 6, 8, 38⟩,
  ⟨203, 129, 6, 8, 58⟩,
  ⟨203, 130, 6, 8, 58⟩,
  ⟨203, 136, 6, 8, 58⟩,
  ⟨203, 137, 4, 8, 68⟩,
  ⟨203, 138, 6, 8, 68⟩,
  ⟨203, 192, 6, 8, 58⟩,
  ⟨203, 194, 6, 8, 68⟩,
  ⟨203, 200, 6, 8, 66⟩,
  ⟨203, 202, 6, 8, 68⟩,
  ⟨204, 4, 8, 8, 32⟩,
  ⟨204, 8, 8, 8, 32⟩,
  ⟨204, 64, 8, 6, 32⟩,
  ⟨204, 68, 8, 8, 48⟩,
  ⟨204, 72, 8, 8, 48⟩,
  ⟨204, 128, 8, 8, 32⟩,
  ⟨204, 132, 6, 8, 50⟩,
  ⟨204, 136, 6, 8, 50⟩,
  ⟨204, 192, 6, 8, 50⟩,
  ⟨204, 196, 6, 10, 52⟩,
  ⟨204, 200, 6, 10, 52⟩,
  ⟨205, 1, 6, 6, 38⟩,
  ⟨205, 4, 6, 6, 38⟩,
  ⟨205, 5, 6, 6, 60⟩,
  ⟨205, 8, 6, 6, 38⟩,
  ⟨205, 9, 6, 6, 58⟩,
  ⟨205, 64, 6, 6, 38⟩,
  ⟨205, 68, 6, 6, 58⟩,
  ⟨205, 72, 6, 8, 56⟩,
  ⟨205, 128, 6, 8, 36⟩,
  ⟨205, 129, 6, 8, 56⟩,
  ⟨205, 132, 6, 8, 56⟩,
  ⟨205, 133, 6, 8, 68⟩,
  ⟨205, 136, 6, 8, 56⟩,
  ⟨205, 137, 4, 8, 66⟩,
  ⟨205, 192, 6, 8, 56⟩,
  ⟨205, 196, 4, 8, 66⟩,
  ⟨205, 200, 4, 8, 62⟩]

theorem erdos1011PriceS9A5L7Range202Keys : erdos1011PriceS9A5L7Range202Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range202Domain 202 4 := by decide +kernel

theorem erdos1011PriceS9A5L7Range202Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range202Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range202 {R J : Nat}
    (hR : 202 ≤ R ∧ R < 206) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range202Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range202Keys erdos1011PriceS9A5L7Range202Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range202

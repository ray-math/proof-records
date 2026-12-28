import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range170Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range170Table : List Erdos1011PriceWitness := [
  ⟨170, 2, 8, 6, 36⟩,
  ⟨170, 8, 8, 6, 34⟩,
  ⟨170, 10, 8, 6, 52⟩,
  ⟨170, 32, 8, 6, 36⟩,
  ⟨170, 34, 8, 6, 52⟩,
  ⟨170, 40, 8, 6, 52⟩,
  ⟨170, 42, 8, 8, 52⟩,
  ⟨170, 128, 6, 10, 32⟩,
  ⟨170, 130, 6, 10, 46⟩,
  ⟨170, 136, 6, 8, 48⟩,
  ⟨170, 138, 6, 10, 50⟩,
  ⟨170, 160, 6, 10, 46⟩,
  ⟨170, 162, 4, 10, 46⟩,
  ⟨170, 168, 6, 10, 50⟩,
  ⟨170, 170, 0, 10, 40⟩,
  ⟨171, 1, 8, 6, 42⟩,
  ⟨171, 2, 8, 6, 42⟩,
  ⟨171, 8, 8, 4, 40⟩,
  ⟨171, 9, 6, 6, 64⟩,
  ⟨171, 10, 6, 6, 66⟩,
  ⟨171, 32, 8, 4, 40⟩,
  ⟨171, 33, 6, 6, 66⟩,
  ⟨171, 34, 6, 6, 64⟩,
  ⟨171, 40, 8, 6, 62⟩,
  ⟨171, 41, 6, 6, 74⟩,
  ⟨171, 42, 6, 6, 74⟩,
  ⟨171, 128, 6, 8, 38⟩,
  ⟨171, 129, 4, 8, 58⟩,
  ⟨171, 130, 4, 8, 58⟩,
  ⟨171, 136, 6, 8, 58⟩,
  ⟨171, 137, 4, 8, 64⟩,
  ⟨171, 138, 4, 8, 66⟩,
  ⟨171, 160, 6, 8, 58⟩,
  ⟨171, 161, 4, 8, 66⟩,
  ⟨171, 162, 4, 8, 64⟩,
  ⟨171, 168, 6, 8, 66⟩,
  ⟨171, 169, 4, 8, 66⟩,
  ⟨171, 170, 4, 8, 66⟩,
  ⟨172, 4, 8, 8, 34⟩,
  ⟨172, 8, 8, 6, 34⟩,
  ⟨172, 32, 8, 6, 32⟩,
  ⟨172, 36, 8, 8, 50⟩,
  ⟨172, 40, 8, 8, 50⟩,
  ⟨172, 128, 6, 8, 34⟩,
  ⟨172, 132, 6, 10, 46⟩,
  ⟨172, 136, 6, 8, 48⟩,
  ⟨172, 160, 6, 8, 48⟩,
  ⟨172, 164, 6, 10, 50⟩,
  ⟨172, 168, 6, 10, 52⟩,
  ⟨173, 1, 8, 4, 40⟩,
  ⟨173, 4, 8, 6, 42⟩,
  ⟨173, 5, 6, 6, 66⟩,
  ⟨173, 8, 8, 6, 42⟩,
  ⟨173, 9, 6, 6, 64⟩,
  ⟨173, 32, 8, 4, 40⟩,
  ⟨173, 33, 8, 6, 62⟩,
  ⟨173, 36, 6, 6, 64⟩,
  ⟨173, 37, 6, 6, 74⟩,
  ⟨173, 40, 6, 6, 66⟩,
  ⟨173, 41, 6, 6, 74⟩,
  ⟨173, 128, 6, 8, 38⟩,
  ⟨173, 129, 6, 8, 58⟩,
  ⟨173, 132, 4, 8, 58⟩,
  ⟨173, 133, 4, 8, 66⟩,
  ⟨173, 136, 4, 8, 58⟩,
  ⟨173, 137, 4, 8, 64⟩,
  ⟨173, 160, 6, 8, 58⟩,
  ⟨173, 161, 6, 8, 66⟩,
  ⟨173, 164, 4, 8, 64⟩,
  ⟨173, 165, 4, 8, 66⟩,
  ⟨173, 168, 4, 8, 66⟩,
  ⟨173, 169, 4, 8, 66⟩]

theorem erdos1011PriceS9A5L7Range170Keys : erdos1011PriceS9A5L7Range170Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range170Domain 170 4 := by decide +kernel

theorem erdos1011PriceS9A5L7Range170Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range170Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range170 {R J : Nat}
    (hR : 170 ≤ R ∧ R < 174) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range170Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range170Keys erdos1011PriceS9A5L7Range170Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range170

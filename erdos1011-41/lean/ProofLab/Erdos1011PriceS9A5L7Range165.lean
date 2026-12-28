import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range165Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range165Table : List Erdos1011PriceWitness := [
  ⟨165, 1, 8, 6, 34⟩,
  ⟨165, 4, 8, 6, 36⟩,
  ⟨165, 5, 8, 6, 52⟩,
  ⟨165, 32, 8, 6, 36⟩,
  ⟨165, 33, 8, 6, 52⟩,
  ⟨165, 36, 8, 6, 52⟩,
  ⟨165, 37, 8, 8, 52⟩,
  ⟨165, 128, 6, 10, 32⟩,
  ⟨165, 129, 6, 8, 48⟩,
  ⟨165, 132, 6, 10, 46⟩,
  ⟨165, 133, 6, 10, 50⟩,
  ⟨165, 160, 6, 10, 46⟩,
  ⟨165, 161, 6, 10, 50⟩,
  ⟨165, 164, 4, 10, 46⟩,
  ⟨165, 165, 0, 10, 40⟩,
  ⟨166, 2, 8, 8, 32⟩,
  ⟨166, 4, 8, 8, 32⟩,
  ⟨166, 32, 8, 6, 32⟩,
  ⟨166, 34, 8, 8, 48⟩,
  ⟨166, 36, 8, 8, 48⟩,
  ⟨166, 128, 8, 8, 32⟩,
  ⟨166, 130, 6, 8, 50⟩,
  ⟨166, 132, 6, 8, 50⟩,
  ⟨166, 160, 6, 8, 50⟩,
  ⟨166, 162, 6, 10, 52⟩,
  ⟨166, 164, 6, 10, 52⟩,
  ⟨167, 1, 8, 6, 38⟩,
  ⟨167, 2, 6, 8, 38⟩,
  ⟨167, 4, 6, 6, 40⟩,
  ⟨167, 5, 6, 6, 60⟩,
  ⟨167, 32, 8, 4, 38⟩,
  ⟨167, 33, 6, 6, 60⟩,
  ⟨167, 34, 6, 8, 58⟩,
  ⟨167, 36, 6, 6, 58⟩,
  ⟨167, 37, 6, 8, 68⟩,
  ⟨167, 128, 6, 8, 38⟩,
  ⟨167, 129, 6, 8, 58⟩,
  ⟨167, 130, 6, 8, 58⟩,
  ⟨167, 132, 6, 8, 58⟩,
  ⟨167, 133, 6, 8, 68⟩,
  ⟨167, 160, 6, 8, 58⟩,
  ⟨167, 161, 6, 8, 68⟩,
  ⟨167, 162, 4, 8, 68⟩,
  ⟨167, 164, 6, 8, 66⟩,
  ⟨167, 165, 6, 8, 68⟩,
  ⟨168, 8, 10, 6, 28⟩,
  ⟨168, 32, 10, 6, 28⟩,
  ⟨168, 40, 10, 8, 36⟩,
  ⟨168, 128, 6, 10, 26⟩,
  ⟨168, 136, 6, 10, 34⟩,
  ⟨168, 160, 6, 10, 34⟩,
  ⟨168, 168, 0, 10, 30⟩,
  ⟨169, 1, 8, 6, 36⟩,
  ⟨169, 8, 8, 6, 36⟩,
  ⟨169, 9, 8, 6, 52⟩,
  ⟨169, 32, 8, 6, 34⟩,
  ⟨169, 33, 8, 6, 52⟩,
  ⟨169, 40, 8, 6, 52⟩,
  ⟨169, 41, 8, 8, 52⟩,
  ⟨169, 128, 6, 10, 32⟩,
  ⟨169, 129, 6, 10, 46⟩,
  ⟨169, 136, 6, 10, 46⟩,
  ⟨169, 137, 4, 10, 46⟩,
  ⟨169, 160, 6, 8, 48⟩,
  ⟨169, 161, 6, 10, 50⟩,
  ⟨169, 168, 6, 10, 50⟩,
  ⟨169, 169, 0, 10, 40⟩]

theorem erdos1011PriceS9A5L7Range165Keys : erdos1011PriceS9A5L7Range165Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range165Domain 165 5 := by decide +kernel

theorem erdos1011PriceS9A5L7Range165Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range165Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range165 {R J : Nat}
    (hR : 165 ≤ R ∧ R < 170) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range165Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range165Keys erdos1011PriceS9A5L7Range165Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range165

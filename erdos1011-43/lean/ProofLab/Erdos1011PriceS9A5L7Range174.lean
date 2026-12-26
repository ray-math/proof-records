import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range174Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range174Table : List Erdos1011PriceWitness := [
  ⟨174, 2, 6, 6, 40⟩,
  ⟨174, 4, 6, 8, 38⟩,
  ⟨174, 8, 8, 6, 38⟩,
  ⟨174, 10, 6, 6, 60⟩,
  ⟨174, 32, 8, 4, 38⟩,
  ⟨174, 34, 6, 6, 58⟩,
  ⟨174, 36, 6, 8, 58⟩,
  ⟨174, 40, 6, 6, 60⟩,
  ⟨174, 42, 6, 8, 68⟩,
  ⟨174, 128, 6, 8, 38⟩,
  ⟨174, 130, 6, 8, 58⟩,
  ⟨174, 132, 6, 8, 58⟩,
  ⟨174, 136, 6, 8, 58⟩,
  ⟨174, 138, 6, 8, 68⟩,
  ⟨174, 160, 6, 8, 58⟩,
  ⟨174, 162, 6, 8, 66⟩,
  ⟨174, 164, 4, 8, 68⟩,
  ⟨174, 168, 6, 8, 68⟩,
  ⟨174, 170, 6, 8, 68⟩,
  ⟨175, 1, 6, 4, 42⟩,
  ⟨175, 2, 6, 6, 42⟩,
  ⟨175, 4, 6, 6, 42⟩,
  ⟨175, 5, 6, 6, 68⟩,
  ⟨175, 8, 6, 4, 42⟩,
  ⟨175, 9, 6, 6, 66⟩,
  ⟨175, 10, 6, 6, 68⟩,
  ⟨175, 32, 6, 2, 40⟩,
  ⟨175, 33, 6, 4, 66⟩,
  ⟨175, 34, 6, 6, 66⟩,
  ⟨175, 36, 6, 6, 66⟩,
  ⟨175, 37, 5, 6, 82⟩,
  ⟨175, 40, 6, 4, 66⟩,
  ⟨175, 41, 6, 6, 80⟩,
  ⟨175, 42, 5, 6, 82⟩,
  ⟨175, 128, 6, 6, 42⟩,
  ⟨175, 129, 6, 6, 68⟩,
  ⟨175, 130, 4, 8, 64⟩,
  ⟨175, 132, 4, 8, 64⟩,
  ⟨175, 133, 4, 8, 76⟩,
  ⟨175, 136, 6, 6, 68⟩,
  ⟨175, 137, 4, 8, 80⟩,
  ⟨175, 138, 4, 8, 76⟩,
  ⟨175, 160, 6, 6, 66⟩,
  ⟨175, 161, 4, 6, 82⟩,
  ⟨175, 162, 4, 8, 76⟩,
  ⟨175, 164, 4, 8, 76⟩,
  ⟨175, 165, 4, 8, 82⟩,
  ⟨175, 168, 4, 6, 82⟩,
  ⟨175, 169, 4, 8, 86⟩,
  ⟨175, 170, 4, 8, 82⟩,
  ⟨176, 16, 8, 8, 26⟩,
  ⟨176, 32, 8, 8, 26⟩,
  ⟨176, 128, 8, 8, 26⟩,
  ⟨176, 144, 8, 10, 36⟩,
  ⟨176, 160, 8, 10, 36⟩,
  ⟨177, 1, 8, 6, 32⟩,
  ⟨177, 16, 8, 8, 34⟩,
  ⟨177, 17, 8, 8, 50⟩,
  ⟨177, 32, 8, 6, 34⟩,
  ⟨177, 33, 8, 8, 50⟩,
  ⟨177, 128, 6, 8, 34⟩,
  ⟨177, 129, 6, 8, 48⟩,
  ⟨177, 144, 6, 10, 46⟩,
  ⟨177, 145, 6, 10, 50⟩,
  ⟨177, 160, 6, 8, 48⟩,
  ⟨177, 161, 6, 10, 52⟩,
  ⟨178, 2, 8, 6, 32⟩,
  ⟨178, 16, 8, 8, 32⟩,
  ⟨178, 18, 8, 8, 48⟩,
  ⟨178, 32, 8, 8, 32⟩,
  ⟨178, 34, 8, 8, 48⟩,
  ⟨178, 128, 8, 8, 32⟩,
  ⟨178, 130, 6, 8, 50⟩,
  ⟨178, 144, 6, 8, 50⟩,
  ⟨178, 146, 6, 10, 52⟩,
  ⟨178, 160, 6, 8, 50⟩,
  ⟨178, 162, 6, 10, 52⟩]

theorem erdos1011PriceS9A5L7Range174Keys : erdos1011PriceS9A5L7Range174Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range174Domain 174 5 := by decide +kernel

theorem erdos1011PriceS9A5L7Range174Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range174Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range174 {R J : Nat}
    (hR : 174 ≤ R ∧ R < 179) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range174Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range174Keys erdos1011PriceS9A5L7Range174Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range174

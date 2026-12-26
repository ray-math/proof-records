import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range227Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range227Table : List Erdos1011PriceWitness := [
  ⟨227, 1, 6, 6, 36⟩,
  ⟨227, 2, 6, 6, 36⟩,
  ⟨227, 32, 6, 6, 36⟩,
  ⟨227, 33, 6, 8, 56⟩,
  ⟨227, 34, 6, 6, 56⟩,
  ⟨227, 64, 6, 6, 36⟩,
  ⟨227, 66, 6, 8, 56⟩,
  ⟨227, 128, 6, 6, 36⟩,
  ⟨227, 129, 6, 8, 56⟩,
  ⟨227, 130, 6, 8, 56⟩,
  ⟨227, 160, 6, 8, 56⟩,
  ⟨227, 161, 6, 8, 68⟩,
  ⟨227, 162, 6, 8, 66⟩,
  ⟨227, 192, 6, 8, 56⟩,
  ⟨227, 194, 6, 8, 68⟩,
  ⟨228, 4, 8, 6, 32⟩,
  ⟨228, 32, 8, 8, 32⟩,
  ⟨228, 36, 8, 8, 48⟩,
  ⟨228, 64, 8, 8, 32⟩,
  ⟨228, 68, 8, 8, 48⟩,
  ⟨228, 128, 8, 8, 32⟩,
  ⟨228, 132, 6, 8, 50⟩,
  ⟨228, 160, 6, 8, 50⟩,
  ⟨228, 164, 6, 10, 52⟩,
  ⟨228, 192, 6, 8, 50⟩,
  ⟨228, 196, 6, 10, 52⟩,
  ⟨229, 1, 8, 6, 38⟩,
  ⟨229, 4, 8, 4, 38⟩,
  ⟨229, 5, 6, 6, 60⟩,
  ⟨229, 32, 6, 6, 40⟩,
  ⟨229, 33, 6, 6, 60⟩,
  ⟨229, 36, 6, 6, 58⟩,
  ⟨229, 37, 6, 8, 68⟩,
  ⟨229, 64, 6, 8, 38⟩,
  ⟨229, 68, 6, 8, 58⟩,
  ⟨229, 128, 6, 8, 38⟩,
  ⟨229, 129, 6, 8, 58⟩,
  ⟨229, 132, 6, 8, 58⟩,
  ⟨229, 133, 6, 8, 68⟩,
  ⟨229, 160, 6, 8, 58⟩,
  ⟨229, 161, 6, 8, 68⟩,
  ⟨229, 164, 6, 8, 66⟩,
  ⟨229, 165, 6, 8, 68⟩,
  ⟨229, 192, 6, 8, 58⟩,
  ⟨229, 196, 4, 8, 68⟩,
  ⟨230, 2, 6, 6, 38⟩,
  ⟨230, 4, 6, 6, 38⟩,
  ⟨230, 32, 6, 6, 38⟩,
  ⟨230, 34, 6, 6, 58⟩,
  ⟨230, 36, 6, 8, 56⟩,
  ⟨230, 64, 6, 6, 38⟩,
  ⟨230, 66, 6, 6, 60⟩,
  ⟨230, 68, 6, 6, 58⟩,
  ⟨230, 128, 6, 8, 36⟩,
  ⟨230, 130, 6, 8, 56⟩,
  ⟨230, 132, 6, 8, 56⟩,
  ⟨230, 160, 6, 8, 56⟩,
  ⟨230, 162, 4, 8, 66⟩,
  ⟨230, 164, 4, 8, 62⟩,
  ⟨230, 192, 6, 8, 56⟩,
  ⟨230, 194, 6, 8, 68⟩,
  ⟨230, 196, 4, 8, 66⟩]

theorem erdos1011PriceS9A5L7Range227Keys : erdos1011PriceS9A5L7Range227Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range227Domain 227 4 := by decide +kernel

theorem erdos1011PriceS9A5L7Range227Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range227Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range227 {R J : Nat}
    (hR : 227 ≤ R ∧ R < 231) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range227Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range227Keys erdos1011PriceS9A5L7Range227Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range227

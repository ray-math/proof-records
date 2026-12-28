import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range158Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range158Table : List Erdos1011PriceWitness := [
  ⟨158, 2, 6, 6, 36⟩,
  ⟨158, 4, 6, 6, 36⟩,
  ⟨158, 8, 6, 6, 36⟩,
  ⟨158, 10, 6, 8, 56⟩,
  ⟨158, 16, 6, 6, 36⟩,
  ⟨158, 18, 6, 6, 56⟩,
  ⟨158, 20, 6, 8, 56⟩,
  ⟨158, 128, 6, 6, 36⟩,
  ⟨158, 130, 6, 8, 56⟩,
  ⟨158, 132, 6, 8, 56⟩,
  ⟨158, 136, 6, 8, 56⟩,
  ⟨158, 138, 6, 8, 68⟩,
  ⟨158, 144, 6, 8, 56⟩,
  ⟨158, 146, 6, 8, 66⟩,
  ⟨158, 148, 6, 8, 68⟩,
  ⟨159, 1, 6, 4, 36⟩,
  ⟨159, 2, 6, 6, 36⟩,
  ⟨159, 4, 6, 6, 36⟩,
  ⟨159, 5, 4, 6, 60⟩,
  ⟨159, 8, 6, 6, 36⟩,
  ⟨159, 9, 4, 6, 60⟩,
  ⟨159, 10, 4, 6, 60⟩,
  ⟨159, 16, 6, 4, 36⟩,
  ⟨159, 17, 4, 6, 60⟩,
  ⟨159, 18, 4, 6, 60⟩,
  ⟨159, 20, 4, 6, 60⟩,
  ⟨159, 21, 4, 6, 72⟩,
  ⟨159, 128, 6, 6, 36⟩,
  ⟨159, 129, 4, 6, 60⟩,
  ⟨159, 130, 4, 6, 60⟩,
  ⟨159, 132, 4, 6, 60⟩,
  ⟨159, 133, 4, 8, 72⟩,
  ⟨159, 136, 4, 6, 60⟩,
  ⟨159, 137, 4, 8, 72⟩,
  ⟨159, 138, 4, 8, 72⟩,
  ⟨159, 144, 4, 6, 60⟩,
  ⟨159, 145, 4, 6, 72⟩,
  ⟨159, 146, 4, 8, 72⟩,
  ⟨159, 148, 4, 8, 72⟩,
  ⟨159, 149, 4, 8, 78⟩,
  ⟨160, 32, 10, 8, 18⟩,
  ⟨160, 128, 8, 10, 18⟩,
  ⟨160, 160, 0, 10, 20⟩,
  ⟨161, 1, 10, 6, 28⟩,
  ⟨161, 32, 10, 6, 28⟩,
  ⟨161, 33, 10, 8, 36⟩,
  ⟨161, 128, 6, 10, 26⟩,
  ⟨161, 129, 6, 10, 34⟩,
  ⟨161, 160, 6, 10, 34⟩,
  ⟨161, 161, 0, 10, 30⟩,
  ⟨162, 2, 8, 8, 28⟩,
  ⟨162, 32, 8, 8, 28⟩,
  ⟨162, 34, 8, 8, 36⟩,
  ⟨162, 128, 8, 10, 26⟩,
  ⟨162, 130, 6, 10, 36⟩,
  ⟨162, 160, 6, 10, 36⟩,
  ⟨162, 162, 0, 10, 30⟩,
  ⟨163, 1, 8, 6, 34⟩,
  ⟨163, 2, 8, 8, 34⟩,
  ⟨163, 32, 8, 6, 32⟩,
  ⟨163, 33, 8, 8, 50⟩,
  ⟨163, 34, 8, 8, 50⟩,
  ⟨163, 128, 6, 8, 34⟩,
  ⟨163, 129, 6, 8, 48⟩,
  ⟨163, 130, 6, 10, 46⟩,
  ⟨163, 160, 6, 8, 48⟩,
  ⟨163, 161, 6, 10, 52⟩,
  ⟨163, 162, 6, 10, 50⟩,
  ⟨164, 4, 8, 8, 28⟩,
  ⟨164, 32, 8, 8, 28⟩,
  ⟨164, 36, 8, 8, 36⟩,
  ⟨164, 128, 8, 10, 26⟩,
  ⟨164, 132, 6, 10, 36⟩,
  ⟨164, 160, 6, 10, 36⟩,
  ⟨164, 164, 0, 10, 30⟩]

theorem erdos1011PriceS9A5L7Range158Keys : erdos1011PriceS9A5L7Range158Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range158Domain 158 7 := by decide +kernel

theorem erdos1011PriceS9A5L7Range158Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range158Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range158 {R J : Nat}
    (hR : 158 ≤ R ∧ R < 165) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range158Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range158Keys erdos1011PriceS9A5L7Range158Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range158

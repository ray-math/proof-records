import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range223Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range223Table : List Erdos1011PriceWitness := [
  ⟨223, 1, 4, 4, 38⟩,
  ⟨223, 2, 4, 4, 38⟩,
  ⟨223, 4, 4, 4, 38⟩,
  ⟨223, 5, 4, 6, 60⟩,
  ⟨223, 8, 4, 4, 38⟩,
  ⟨223, 9, 4, 6, 60⟩,
  ⟨223, 10, 4, 6, 60⟩,
  ⟨223, 16, 4, 2, 38⟩,
  ⟨223, 17, 4, 4, 60⟩,
  ⟨223, 18, 4, 4, 60⟩,
  ⟨223, 20, 4, 4, 60⟩,
  ⟨223, 21, 4, 6, 76⟩,
  ⟨223, 64, 4, 2, 38⟩,
  ⟨223, 66, 4, 4, 60⟩,
  ⟨223, 68, 4, 4, 60⟩,
  ⟨223, 72, 4, 4, 60⟩,
  ⟨223, 74, 4, 6, 76⟩,
  ⟨223, 80, 4, 4, 60⟩,
  ⟨223, 82, 4, 6, 76⟩,
  ⟨223, 84, 4, 6, 76⟩,
  ⟨223, 128, 4, 4, 38⟩,
  ⟨223, 129, 4, 6, 60⟩,
  ⟨223, 130, 4, 6, 60⟩,
  ⟨223, 132, 4, 6, 60⟩,
  ⟨223, 133, 3, 8, 76⟩,
  ⟨223, 136, 4, 6, 60⟩,
  ⟨223, 137, 3, 8, 74⟩,
  ⟨223, 138, 3, 8, 76⟩,
  ⟨223, 144, 4, 4, 60⟩,
  ⟨223, 145, 4, 6, 76⟩,
  ⟨223, 146, 4, 6, 76⟩,
  ⟨223, 148, 4, 6, 76⟩,
  ⟨223, 149, 3, 8, 85⟩,
  ⟨223, 192, 4, 4, 60⟩,
  ⟨223, 194, 4, 6, 76⟩,
  ⟨223, 196, 4, 6, 76⟩,
  ⟨223, 200, 4, 6, 76⟩,
  ⟨223, 202, 3, 8, 85⟩,
  ⟨223, 208, 4, 6, 76⟩,
  ⟨223, 210, 4, 8, 88⟩,
  ⟨223, 212, 4, 8, 88⟩,
  ⟨224, 32, 8, 8, 26⟩,
  ⟨224, 64, 8, 8, 26⟩,
  ⟨224, 128, 8, 8, 26⟩,
  ⟨224, 160, 8, 10, 36⟩,
  ⟨224, 192, 8, 10, 36⟩,
  ⟨225, 1, 8, 6, 32⟩,
  ⟨225, 32, 8, 6, 32⟩,
  ⟨225, 33, 8, 8, 48⟩,
  ⟨225, 64, 8, 8, 32⟩,
  ⟨225, 128, 8, 8, 32⟩,
  ⟨225, 129, 6, 8, 50⟩,
  ⟨225, 160, 6, 8, 50⟩,
  ⟨225, 161, 6, 10, 54⟩,
  ⟨225, 192, 6, 10, 48⟩,
  ⟨226, 2, 8, 6, 32⟩,
  ⟨226, 32, 8, 8, 34⟩,
  ⟨226, 34, 8, 8, 50⟩,
  ⟨226, 64, 8, 6, 34⟩,
  ⟨226, 66, 8, 8, 50⟩,
  ⟨226, 128, 6, 8, 34⟩,
  ⟨226, 130, 6, 8, 48⟩,
  ⟨226, 160, 6, 10, 46⟩,
  ⟨226, 162, 6, 10, 50⟩,
  ⟨226, 192, 6, 8, 48⟩,
  ⟨226, 194, 6, 10, 52⟩]

theorem erdos1011PriceS9A5L7Range223Keys : erdos1011PriceS9A5L7Range223Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range223Domain 223 4 := by decide +kernel

theorem erdos1011PriceS9A5L7Range223Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range223Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range223 {R J : Nat}
    (hR : 223 ≤ R ∧ R < 227) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range223Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range223Keys erdos1011PriceS9A5L7Range223Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range223

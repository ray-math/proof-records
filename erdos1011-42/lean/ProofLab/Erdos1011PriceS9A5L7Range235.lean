import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range235Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range235Table : List Erdos1011PriceWitness := [
  ⟨235, 1, 6, 6, 42⟩,
  ⟨235, 2, 6, 4, 42⟩,
  ⟨235, 8, 6, 2, 40⟩,
  ⟨235, 9, 6, 6, 66⟩,
  ⟨235, 10, 6, 4, 66⟩,
  ⟨235, 32, 6, 4, 42⟩,
  ⟨235, 33, 6, 6, 68⟩,
  ⟨235, 34, 6, 6, 66⟩,
  ⟨235, 40, 6, 4, 66⟩,
  ⟨235, 41, 5, 6, 82⟩,
  ⟨235, 42, 6, 6, 80⟩,
  ⟨235, 64, 6, 6, 42⟩,
  ⟨235, 66, 6, 6, 68⟩,
  ⟨235, 72, 6, 6, 66⟩,
  ⟨235, 74, 5, 6, 82⟩,
  ⟨235, 128, 6, 6, 42⟩,
  ⟨235, 129, 4, 8, 64⟩,
  ⟨235, 130, 6, 6, 68⟩,
  ⟨235, 136, 6, 6, 66⟩,
  ⟨235, 137, 4, 8, 76⟩,
  ⟨235, 138, 4, 6, 82⟩,
  ⟨235, 160, 6, 6, 68⟩,
  ⟨235, 161, 4, 8, 76⟩,
  ⟨235, 162, 4, 8, 80⟩,
  ⟨235, 168, 4, 6, 82⟩,
  ⟨235, 169, 4, 8, 82⟩,
  ⟨235, 170, 4, 8, 86⟩,
  ⟨235, 192, 4, 8, 64⟩,
  ⟨235, 194, 4, 8, 76⟩,
  ⟨235, 200, 4, 8, 76⟩,
  ⟨235, 202, 4, 8, 82⟩,
  ⟨236, 4, 6, 6, 38⟩,
  ⟨236, 8, 6, 6, 38⟩,
  ⟨236, 32, 6, 6, 38⟩,
  ⟨236, 36, 6, 6, 58⟩,
  ⟨236, 40, 6, 6, 60⟩,
  ⟨236, 64, 6, 6, 38⟩,
  ⟨236, 68, 6, 8, 56⟩,
  ⟨236, 72, 6, 6, 58⟩,
  ⟨236, 128, 6, 8, 36⟩,
  ⟨236, 132, 6, 8, 56⟩,
  ⟨236, 136, 6, 8, 56⟩,
  ⟨236, 160, 6, 8, 56⟩,
  ⟨236, 164, 4, 8, 66⟩,
  ⟨236, 168, 6, 8, 68⟩,
  ⟨236, 192, 6, 8, 56⟩,
  ⟨236, 196, 4, 8, 62⟩,
  ⟨236, 200, 4, 8, 66⟩,
  ⟨237, 1, 6, 4, 40⟩,
  ⟨237, 4, 6, 4, 40⟩,
  ⟨237, 5, 6, 6, 66⟩,
  ⟨237, 8, 6, 4, 40⟩,
  ⟨237, 9, 6, 6, 64⟩,
  ⟨237, 32, 6, 4, 40⟩,
  ⟨237, 33, 6, 6, 64⟩,
  ⟨237, 36, 6, 6, 64⟩,
  ⟨237, 37, 5, 6, 80⟩,
  ⟨237, 40, 6, 6, 66⟩,
  ⟨237, 41, 5, 6, 80⟩,
  ⟨237, 64, 6, 6, 40⟩,
  ⟨237, 68, 4, 6, 64⟩,
  ⟨237, 72, 4, 6, 64⟩,
  ⟨237, 128, 6, 6, 40⟩,
  ⟨237, 129, 4, 6, 64⟩,
  ⟨237, 132, 4, 6, 64⟩,
  ⟨237, 133, 4, 8, 76⟩,
  ⟨237, 136, 4, 6, 64⟩,
  ⟨237, 137, 4, 8, 74⟩,
  ⟨237, 160, 4, 6, 64⟩,
  ⟨237, 161, 4, 8, 74⟩,
  ⟨237, 164, 4, 8, 74⟩,
  ⟨237, 165, 4, 8, 80⟩,
  ⟨237, 168, 4, 8, 76⟩,
  ⟨237, 169, 4, 8, 80⟩,
  ⟨237, 192, 4, 8, 58⟩,
  ⟨237, 196, 4, 8, 70⟩,
  ⟨237, 200, 4, 8, 70⟩]

theorem erdos1011PriceS9A5L7Range235Keys : erdos1011PriceS9A5L7Range235Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range235Domain 235 3 := by decide +kernel

theorem erdos1011PriceS9A5L7Range235Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range235Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range235 {R J : Nat}
    (hR : 235 ≤ R ∧ R < 238) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range235Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range235Keys erdos1011PriceS9A5L7Range235Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range235

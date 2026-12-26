import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range238Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range238Table : List Erdos1011PriceWitness := [
  ⟨238, 2, 6, 4, 40⟩,
  ⟨238, 4, 6, 6, 40⟩,
  ⟨238, 8, 6, 4, 40⟩,
  ⟨238, 10, 6, 6, 64⟩,
  ⟨238, 32, 6, 4, 40⟩,
  ⟨238, 34, 6, 6, 64⟩,
  ⟨238, 36, 4, 6, 64⟩,
  ⟨238, 40, 6, 6, 66⟩,
  ⟨238, 42, 5, 6, 80⟩,
  ⟨238, 64, 6, 4, 40⟩,
  ⟨238, 66, 6, 6, 66⟩,
  ⟨238, 68, 4, 6, 64⟩,
  ⟨238, 72, 6, 6, 64⟩,
  ⟨238, 74, 5, 6, 80⟩,
  ⟨238, 128, 6, 6, 40⟩,
  ⟨238, 130, 4, 6, 64⟩,
  ⟨238, 132, 4, 8, 58⟩,
  ⟨238, 136, 4, 6, 64⟩,
  ⟨238, 138, 4, 8, 74⟩,
  ⟨238, 160, 4, 6, 64⟩,
  ⟨238, 162, 4, 8, 74⟩,
  ⟨238, 164, 4, 8, 70⟩,
  ⟨238, 168, 4, 8, 76⟩,
  ⟨238, 170, 4, 8, 80⟩,
  ⟨238, 192, 4, 6, 64⟩,
  ⟨238, 194, 4, 8, 76⟩,
  ⟨238, 196, 4, 8, 70⟩,
  ⟨238, 200, 4, 8, 74⟩,
  ⟨238, 202, 4, 8, 80⟩,
  ⟨239, 1, 4, 4, 38⟩,
  ⟨239, 2, 4, 4, 38⟩,
  ⟨239, 4, 4, 4, 38⟩,
  ⟨239, 5, 4, 6, 60⟩,
  ⟨239, 8, 4, 2, 38⟩,
  ⟨239, 9, 4, 4, 60⟩,
  ⟨239, 10, 4, 4, 60⟩,
  ⟨239, 32, 4, 2, 38⟩,
  ⟨239, 33, 4, 4, 60⟩,
  ⟨239, 34, 4, 4, 60⟩,
  ⟨239, 36, 4, 4, 60⟩,
  ⟨239, 37, 4, 6, 76⟩,
  ⟨239, 40, 4, 4, 60⟩,
  ⟨239, 41, 4, 6, 76⟩,
  ⟨239, 42, 4, 6, 76⟩,
  ⟨239, 64, 4, 4, 38⟩,
  ⟨239, 66, 4, 6, 60⟩,
  ⟨239, 68, 4, 6, 60⟩,
  ⟨239, 72, 4, 4, 60⟩,
  ⟨239, 74, 4, 6, 76⟩,
  ⟨239, 128, 4, 4, 38⟩,
  ⟨239, 129, 4, 6, 60⟩,
  ⟨239, 130, 4, 6, 60⟩,
  ⟨239, 132, 4, 6, 60⟩,
  ⟨239, 133, 3, 8, 76⟩,
  ⟨239, 136, 4, 4, 60⟩,
  ⟨239, 137, 4, 6, 76⟩,
  ⟨239, 138, 4, 6, 76⟩,
  ⟨239, 160, 4, 4, 60⟩,
  ⟨239, 161, 4, 6, 76⟩,
  ⟨239, 162, 4, 6, 76⟩,
  ⟨239, 164, 4, 6, 76⟩,
  ⟨239, 165, 3, 8, 85⟩,
  ⟨239, 168, 4, 6, 76⟩,
  ⟨239, 169, 4, 8, 88⟩,
  ⟨239, 170, 4, 8, 88⟩,
  ⟨239, 192, 4, 6, 60⟩,
  ⟨239, 194, 3, 8, 76⟩,
  ⟨239, 196, 3, 8, 74⟩,
  ⟨239, 200, 4, 6, 76⟩,
  ⟨239, 202, 3, 8, 85⟩,
  ⟨240, 16, 8, 6, 32⟩,
  ⟨240, 32, 8, 8, 32⟩,
  ⟨240, 64, 8, 6, 32⟩,
  ⟨240, 80, 8, 8, 48⟩,
  ⟨240, 128, 8, 8, 32⟩,
  ⟨240, 144, 6, 8, 50⟩,
  ⟨240, 160, 6, 10, 48⟩,
  ⟨240, 192, 6, 8, 50⟩,
  ⟨240, 208, 6, 10, 54⟩]

theorem erdos1011PriceS9A5L7Range238Keys : erdos1011PriceS9A5L7Range238Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range238Domain 238 3 := by decide +kernel

theorem erdos1011PriceS9A5L7Range238Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range238Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range238 {R J : Nat}
    (hR : 238 ≤ R ∧ R < 241) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range238Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range238Keys erdos1011PriceS9A5L7Range238Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range238

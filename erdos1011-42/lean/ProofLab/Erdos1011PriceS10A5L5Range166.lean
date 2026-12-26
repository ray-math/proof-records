import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range166Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range166Table : List Erdos1011PriceWitness := [
  ⟨166, 2, 10, 10, 40⟩,
  ⟨166, 4, 10, 10, 40⟩,
  ⟨166, 32, 10, 10, 40⟩,
  ⟨166, 34, 10, 10, 60⟩,
  ⟨166, 36, 10, 10, 60⟩,
  ⟨166, 128, 10, 10, 40⟩,
  ⟨166, 130, 10, 10, 60⟩,
  ⟨166, 132, 10, 10, 60⟩,
  ⟨166, 160, 8, 10, 60⟩,
  ⟨166, 162, 8, 10, 58⟩,
  ⟨166, 164, 8, 10, 58⟩,
  ⟨167, 1, 10, 8, 50⟩,
  ⟨167, 2, 10, 10, 50⟩,
  ⟨167, 4, 10, 8, 50⟩,
  ⟨167, 5, 8, 10, 80⟩,
  ⟨167, 32, 10, 10, 50⟩,
  ⟨167, 33, 8, 10, 78⟩,
  ⟨167, 34, 8, 10, 76⟩,
  ⟨167, 36, 8, 10, 78⟩,
  ⟨167, 37, 8, 10, 86⟩,
  ⟨167, 128, 10, 10, 50⟩,
  ⟨167, 129, 8, 10, 78⟩,
  ⟨167, 130, 8, 10, 76⟩,
  ⟨167, 132, 8, 10, 78⟩,
  ⟨167, 133, 8, 10, 86⟩,
  ⟨167, 160, 8, 10, 76⟩,
  ⟨167, 161, 8, 10, 84⟩,
  ⟨167, 162, 8, 10, 82⟩,
  ⟨167, 164, 8, 10, 84⟩,
  ⟨167, 165, 8, 10, 76⟩,
  ⟨168, 8, 10, 10, 30⟩,
  ⟨168, 32, 10, 10, 30⟩,
  ⟨168, 40, 10, 10, 40⟩,
  ⟨168, 128, 10, 10, 30⟩,
  ⟨168, 136, 10, 10, 40⟩,
  ⟨168, 160, 8, 10, 40⟩,
  ⟨168, 168, 0, 10, 30⟩,
  ⟨169, 1, 10, 8, 40⟩,
  ⟨169, 8, 10, 8, 40⟩,
  ⟨169, 9, 10, 10, 60⟩,
  ⟨169, 32, 10, 10, 40⟩,
  ⟨169, 33, 10, 10, 60⟩,
  ⟨169, 40, 10, 10, 60⟩,
  ⟨169, 41, 10, 10, 60⟩,
  ⟨169, 128, 10, 10, 40⟩,
  ⟨169, 129, 10, 10, 60⟩,
  ⟨169, 136, 10, 10, 60⟩,
  ⟨169, 137, 10, 10, 60⟩,
  ⟨169, 160, 8, 10, 56⟩,
  ⟨169, 161, 8, 10, 56⟩,
  ⟨169, 168, 8, 10, 56⟩,
  ⟨169, 169, 0, 10, 40⟩,
  ⟨170, 2, 10, 8, 40⟩,
  ⟨170, 8, 10, 8, 40⟩,
  ⟨170, 10, 10, 10, 60⟩,
  ⟨170, 32, 10, 10, 40⟩,
  ⟨170, 34, 10, 10, 60⟩,
  ⟨170, 40, 10, 10, 60⟩,
  ⟨170, 42, 10, 10, 60⟩,
  ⟨170, 128, 10, 10, 40⟩,
  ⟨170, 130, 10, 10, 60⟩,
  ⟨170, 136, 10, 10, 60⟩,
  ⟨170, 138, 10, 10, 60⟩,
  ⟨170, 160, 8, 10, 56⟩,
  ⟨170, 162, 8, 10, 56⟩,
  ⟨170, 168, 8, 10, 56⟩,
  ⟨170, 170, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range166Keys : erdos1011PriceS10A5L5Range166Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range166Domain 166 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range166Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range166Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range166 {R J : Nat}
    (hR : 166 ≤ R ∧ R < 171) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range166Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range166Keys erdos1011PriceS10A5L5Range166Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range166

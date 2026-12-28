import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range113Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range113Table : List Erdos1011PriceWitness := [
  ⟨113, 1, 10, 10, 40⟩,
  ⟨113, 16, 10, 10, 40⟩,
  ⟨113, 32, 10, 10, 40⟩,
  ⟨113, 33, 10, 10, 60⟩,
  ⟨113, 48, 10, 10, 60⟩,
  ⟨113, 64, 10, 10, 40⟩,
  ⟨113, 65, 10, 10, 60⟩,
  ⟨113, 80, 10, 10, 60⟩,
  ⟨113, 96, 8, 10, 60⟩,
  ⟨113, 97, 8, 10, 58⟩,
  ⟨113, 112, 8, 10, 58⟩,
  ⟨114, 2, 10, 8, 40⟩,
  ⟨114, 16, 10, 8, 40⟩,
  ⟨114, 18, 10, 10, 60⟩,
  ⟨114, 32, 10, 10, 40⟩,
  ⟨114, 34, 10, 10, 60⟩,
  ⟨114, 48, 10, 10, 60⟩,
  ⟨114, 50, 10, 10, 60⟩,
  ⟨114, 64, 10, 10, 40⟩,
  ⟨114, 66, 10, 10, 60⟩,
  ⟨114, 80, 10, 10, 60⟩,
  ⟨114, 82, 10, 10, 60⟩,
  ⟨114, 96, 8, 10, 56⟩,
  ⟨114, 98, 8, 10, 56⟩,
  ⟨114, 112, 8, 10, 56⟩,
  ⟨114, 114, 0, 10, 40⟩,
  ⟨115, 1, 10, 10, 50⟩,
  ⟨115, 2, 10, 8, 50⟩,
  ⟨115, 16, 10, 8, 50⟩,
  ⟨115, 18, 8, 10, 80⟩,
  ⟨115, 32, 10, 10, 50⟩,
  ⟨115, 33, 8, 10, 76⟩,
  ⟨115, 34, 8, 10, 78⟩,
  ⟨115, 48, 8, 10, 78⟩,
  ⟨115, 50, 8, 10, 86⟩,
  ⟨115, 64, 10, 10, 50⟩,
  ⟨115, 65, 8, 10, 76⟩,
  ⟨115, 66, 8, 10, 78⟩,
  ⟨115, 80, 8, 10, 78⟩,
  ⟨115, 82, 8, 10, 86⟩,
  ⟨115, 96, 8, 10, 76⟩,
  ⟨115, 97, 8, 10, 82⟩,
  ⟨115, 98, 8, 10, 84⟩,
  ⟨115, 112, 8, 10, 84⟩,
  ⟨115, 114, 8, 10, 76⟩,
  ⟨116, 4, 10, 8, 40⟩,
  ⟨116, 16, 10, 8, 40⟩,
  ⟨116, 20, 10, 10, 60⟩,
  ⟨116, 32, 10, 10, 40⟩,
  ⟨116, 36, 10, 10, 60⟩,
  ⟨116, 48, 10, 10, 60⟩,
  ⟨116, 52, 10, 10, 60⟩,
  ⟨116, 64, 10, 10, 40⟩,
  ⟨116, 68, 10, 10, 60⟩,
  ⟨116, 80, 10, 10, 60⟩,
  ⟨116, 84, 10, 10, 60⟩,
  ⟨116, 96, 8, 10, 56⟩,
  ⟨116, 100, 8, 10, 56⟩,
  ⟨116, 112, 8, 10, 56⟩,
  ⟨116, 116, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range113Keys : erdos1011PriceS10A5L5Range113Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range113Domain 113 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range113Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range113Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range113 {R J : Nat}
    (hR : 113 ≤ R ∧ R < 117) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range113Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range113Keys erdos1011PriceS10A5L5Range113Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range113

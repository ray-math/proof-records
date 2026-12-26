import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range175Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range175Table : List Erdos1011PriceWitness := [
  ⟨175, 1, 8, 6, 56⟩,
  ⟨175, 2, 8, 8, 56⟩,
  ⟨175, 4, 8, 8, 56⟩,
  ⟨175, 5, 8, 8, 90⟩,
  ⟨175, 8, 8, 6, 56⟩,
  ⟨175, 9, 8, 8, 90⟩,
  ⟨175, 10, 8, 8, 90⟩,
  ⟨175, 32, 8, 8, 56⟩,
  ⟨175, 33, 8, 8, 90⟩,
  ⟨175, 34, 8, 10, 88⟩,
  ⟨175, 36, 8, 10, 88⟩,
  ⟨175, 37, 8, 10, 106⟩,
  ⟨175, 40, 8, 8, 90⟩,
  ⟨175, 41, 8, 10, 108⟩,
  ⟨175, 42, 8, 10, 106⟩,
  ⟨175, 128, 8, 8, 56⟩,
  ⟨175, 129, 8, 8, 90⟩,
  ⟨175, 130, 8, 10, 88⟩,
  ⟨175, 132, 8, 10, 88⟩,
  ⟨175, 133, 8, 10, 106⟩,
  ⟨175, 136, 8, 8, 90⟩,
  ⟨175, 137, 8, 10, 108⟩,
  ⟨175, 138, 8, 10, 106⟩,
  ⟨175, 160, 8, 10, 88⟩,
  ⟨175, 161, 8, 10, 106⟩,
  ⟨175, 162, 6, 10, 100⟩,
  ⟨175, 164, 6, 10, 100⟩,
  ⟨175, 165, 6, 10, 102⟩,
  ⟨175, 168, 8, 10, 106⟩,
  ⟨175, 169, 8, 10, 108⟩,
  ⟨175, 170, 6, 10, 102⟩,
  ⟨176, 16, 10, 10, 30⟩,
  ⟨176, 32, 10, 10, 30⟩,
  ⟨176, 48, 10, 10, 40⟩,
  ⟨176, 128, 10, 10, 30⟩,
  ⟨176, 144, 10, 10, 40⟩,
  ⟨176, 160, 8, 10, 40⟩,
  ⟨176, 176, 0, 10, 30⟩,
  ⟨177, 1, 10, 10, 40⟩,
  ⟨177, 16, 10, 10, 40⟩,
  ⟨177, 32, 10, 10, 40⟩,
  ⟨177, 33, 10, 10, 60⟩,
  ⟨177, 48, 10, 10, 60⟩,
  ⟨177, 128, 10, 10, 40⟩,
  ⟨177, 129, 10, 10, 60⟩,
  ⟨177, 144, 10, 10, 60⟩,
  ⟨177, 160, 8, 10, 60⟩,
  ⟨177, 161, 8, 10, 58⟩,
  ⟨177, 176, 8, 10, 58⟩,
  ⟨178, 2, 10, 8, 40⟩,
  ⟨178, 16, 10, 8, 40⟩,
  ⟨178, 18, 10, 10, 60⟩,
  ⟨178, 32, 10, 10, 40⟩,
  ⟨178, 34, 10, 10, 60⟩,
  ⟨178, 48, 10, 10, 60⟩,
  ⟨178, 50, 10, 10, 60⟩,
  ⟨178, 128, 10, 10, 40⟩,
  ⟨178, 130, 10, 10, 60⟩,
  ⟨178, 144, 10, 10, 60⟩,
  ⟨178, 146, 10, 10, 60⟩,
  ⟨178, 160, 8, 10, 56⟩,
  ⟨178, 162, 8, 10, 56⟩,
  ⟨178, 176, 8, 10, 56⟩,
  ⟨178, 178, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range175Keys : erdos1011PriceS10A5L5Range175Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range175Domain 175 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range175Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range175Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range175 {R J : Nat}
    (hR : 175 ≤ R ∧ R < 179) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range175Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range175Keys erdos1011PriceS10A5L5Range175Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range175

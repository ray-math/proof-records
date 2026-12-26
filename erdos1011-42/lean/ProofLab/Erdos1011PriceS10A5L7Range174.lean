import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range174Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range174Table : List Erdos1011PriceWitness := [
  ⟨174, 2, 8, 8, 50⟩,
  ⟨174, 4, 8, 10, 48⟩,
  ⟨174, 8, 10, 8, 48⟩,
  ⟨174, 10, 8, 8, 76⟩,
  ⟨174, 32, 10, 6, 48⟩,
  ⟨174, 34, 8, 8, 74⟩,
  ⟨174, 36, 8, 10, 74⟩,
  ⟨174, 40, 8, 8, 76⟩,
  ⟨174, 42, 8, 10, 86⟩,
  ⟨174, 128, 8, 10, 48⟩,
  ⟨174, 130, 8, 10, 72⟩,
  ⟨174, 132, 8, 10, 70⟩,
  ⟨174, 136, 8, 10, 74⟩,
  ⟨174, 138, 8, 10, 82⟩,
  ⟨174, 160, 8, 10, 74⟩,
  ⟨174, 162, 8, 10, 82⟩,
  ⟨174, 164, 8, 10, 80⟩,
  ⟨174, 168, 8, 10, 84⟩,
  ⟨174, 170, 8, 10, 76⟩,
  ⟨175, 1, 8, 6, 54⟩,
  ⟨175, 2, 8, 8, 54⟩,
  ⟨175, 4, 8, 8, 54⟩,
  ⟨175, 5, 8, 8, 88⟩,
  ⟨175, 8, 8, 6, 54⟩,
  ⟨175, 9, 8, 8, 86⟩,
  ⟨175, 10, 8, 8, 88⟩,
  ⟨175, 32, 8, 4, 52⟩,
  ⟨175, 33, 8, 6, 86⟩,
  ⟨175, 34, 8, 8, 86⟩,
  ⟨175, 36, 8, 8, 86⟩,
  ⟨175, 37, 8, 8, 106⟩,
  ⟨175, 40, 8, 6, 86⟩,
  ⟨175, 41, 8, 8, 104⟩,
  ⟨175, 42, 8, 8, 106⟩,
  ⟨175, 128, 8, 8, 54⟩,
  ⟨175, 129, 8, 8, 88⟩,
  ⟨175, 130, 6, 10, 84⟩,
  ⟨175, 132, 6, 10, 84⟩,
  ⟨175, 133, 6, 10, 98⟩,
  ⟨175, 136, 8, 8, 88⟩,
  ⟨175, 137, 8, 10, 106⟩,
  ⟨175, 138, 6, 10, 98⟩,
  ⟨175, 160, 8, 8, 86⟩,
  ⟨175, 161, 8, 8, 106⟩,
  ⟨175, 162, 6, 10, 100⟩,
  ⟨175, 164, 6, 10, 100⟩,
  ⟨175, 165, 6, 10, 102⟩,
  ⟨175, 168, 8, 8, 106⟩,
  ⟨175, 169, 8, 10, 108⟩,
  ⟨175, 170, 6, 10, 102⟩,
  ⟨176, 16, 10, 10, 30⟩,
  ⟨176, 32, 10, 10, 30⟩,
  ⟨176, 128, 10, 10, 30⟩,
  ⟨176, 144, 10, 10, 40⟩,
  ⟨176, 160, 10, 10, 40⟩,
  ⟨177, 1, 10, 8, 38⟩,
  ⟨177, 16, 10, 10, 40⟩,
  ⟨177, 17, 10, 10, 60⟩,
  ⟨177, 32, 10, 8, 40⟩,
  ⟨177, 33, 10, 10, 60⟩,
  ⟨177, 128, 8, 10, 40⟩,
  ⟨177, 129, 8, 10, 58⟩,
  ⟨177, 144, 8, 10, 54⟩,
  ⟨177, 145, 8, 10, 56⟩,
  ⟨177, 160, 8, 10, 56⟩,
  ⟨177, 161, 8, 10, 58⟩,
  ⟨178, 2, 10, 8, 40⟩,
  ⟨178, 16, 10, 10, 40⟩,
  ⟨178, 18, 10, 10, 60⟩,
  ⟨178, 32, 10, 10, 40⟩,
  ⟨178, 34, 10, 10, 60⟩,
  ⟨178, 128, 10, 10, 40⟩,
  ⟨178, 130, 8, 10, 60⟩,
  ⟨178, 144, 8, 10, 58⟩,
  ⟨178, 146, 8, 10, 58⟩,
  ⟨178, 160, 8, 10, 58⟩,
  ⟨178, 162, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L7Range174Keys : erdos1011PriceS10A5L7Range174Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range174Domain 174 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range174Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range174Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range174 {R J : Nat}
    (hR : 174 ≤ R ∧ R < 179) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range174Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range174Keys erdos1011PriceS10A5L7Range174Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range174

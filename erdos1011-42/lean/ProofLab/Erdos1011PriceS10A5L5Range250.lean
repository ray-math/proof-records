import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range250Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range250Table : List Erdos1011PriceWitness := [
  ⟨250, 2, 8, 4, 52⟩,
  ⟨250, 8, 8, 6, 54⟩,
  ⟨250, 10, 8, 6, 86⟩,
  ⟨250, 16, 8, 6, 54⟩,
  ⟨250, 18, 8, 6, 86⟩,
  ⟨250, 32, 8, 8, 54⟩,
  ⟨250, 34, 8, 8, 86⟩,
  ⟨250, 40, 8, 8, 88⟩,
  ⟨250, 42, 8, 8, 106⟩,
  ⟨250, 48, 8, 8, 88⟩,
  ⟨250, 50, 8, 8, 106⟩,
  ⟨250, 64, 8, 8, 54⟩,
  ⟨250, 66, 8, 8, 86⟩,
  ⟨250, 72, 8, 8, 88⟩,
  ⟨250, 74, 8, 8, 106⟩,
  ⟨250, 80, 8, 8, 88⟩,
  ⟨250, 82, 8, 8, 106⟩,
  ⟨250, 96, 6, 10, 84⟩,
  ⟨250, 98, 6, 10, 100⟩,
  ⟨250, 104, 6, 10, 98⟩,
  ⟨250, 106, 6, 10, 102⟩,
  ⟨250, 112, 6, 10, 98⟩,
  ⟨250, 114, 6, 10, 102⟩,
  ⟨250, 128, 8, 8, 54⟩,
  ⟨250, 130, 8, 8, 86⟩,
  ⟨250, 136, 8, 8, 88⟩,
  ⟨250, 138, 8, 8, 106⟩,
  ⟨250, 144, 8, 8, 88⟩,
  ⟨250, 146, 8, 8, 106⟩,
  ⟨250, 160, 6, 10, 84⟩,
  ⟨250, 162, 6, 10, 100⟩,
  ⟨250, 168, 6, 10, 98⟩,
  ⟨250, 170, 6, 10, 102⟩,
  ⟨250, 176, 6, 10, 98⟩,
  ⟨250, 178, 6, 10, 102⟩,
  ⟨250, 192, 6, 10, 84⟩,
  ⟨250, 194, 6, 10, 100⟩,
  ⟨250, 200, 6, 10, 98⟩,
  ⟨250, 202, 6, 10, 102⟩,
  ⟨250, 208, 6, 10, 98⟩,
  ⟨250, 210, 6, 10, 102⟩,
  ⟨250, 224, 4, 10, 88⟩,
  ⟨250, 226, 4, 10, 92⟩,
  ⟨250, 232, 4, 10, 84⟩,
  ⟨250, 234, 4, 10, 80⟩,
  ⟨250, 240, 4, 10, 84⟩,
  ⟨250, 242, 4, 10, 80⟩]

theorem erdos1011PriceS10A5L5Range250Keys : erdos1011PriceS10A5L5Range250Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range250Domain 250 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range250Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range250Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range250 {R J : Nat}
    (hR : 250 ≤ R ∧ R < 251) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range250Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range250Keys erdos1011PriceS10A5L5Range250Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range250

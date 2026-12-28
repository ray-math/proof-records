import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range191Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range191Table : List Erdos1011PriceWitness := [
  ⟨191, 1, 6, 6, 56⟩,
  ⟨191, 2, 6, 6, 56⟩,
  ⟨191, 4, 6, 6, 56⟩,
  ⟨191, 5, 6, 8, 88⟩,
  ⟨191, 8, 6, 6, 56⟩,
  ⟨191, 9, 6, 8, 88⟩,
  ⟨191, 10, 6, 8, 88⟩,
  ⟨191, 16, 6, 6, 56⟩,
  ⟨191, 18, 6, 8, 88⟩,
  ⟨191, 20, 6, 8, 88⟩,
  ⟨191, 32, 6, 6, 56⟩,
  ⟨191, 33, 6, 8, 88⟩,
  ⟨191, 34, 6, 8, 88⟩,
  ⟨191, 36, 6, 8, 88⟩,
  ⟨191, 37, 6, 10, 110⟩,
  ⟨191, 40, 6, 8, 88⟩,
  ⟨191, 41, 6, 10, 110⟩,
  ⟨191, 42, 6, 10, 110⟩,
  ⟨191, 48, 6, 8, 88⟩,
  ⟨191, 50, 6, 10, 110⟩,
  ⟨191, 52, 6, 10, 110⟩,
  ⟨191, 128, 6, 6, 56⟩,
  ⟨191, 129, 6, 8, 88⟩,
  ⟨191, 130, 6, 8, 88⟩,
  ⟨191, 132, 6, 8, 88⟩,
  ⟨191, 133, 6, 10, 110⟩,
  ⟨191, 136, 6, 8, 88⟩,
  ⟨191, 137, 6, 10, 110⟩,
  ⟨191, 138, 6, 10, 110⟩,
  ⟨191, 144, 6, 8, 88⟩,
  ⟨191, 146, 6, 10, 110⟩,
  ⟨191, 148, 6, 10, 110⟩,
  ⟨191, 160, 6, 8, 88⟩,
  ⟨191, 161, 6, 10, 110⟩,
  ⟨191, 162, 6, 10, 110⟩,
  ⟨191, 164, 6, 10, 110⟩,
  ⟨191, 165, 5, 10, 118⟩,
  ⟨191, 168, 6, 10, 110⟩,
  ⟨191, 169, 5, 10, 118⟩,
  ⟨191, 170, 5, 10, 118⟩,
  ⟨191, 176, 6, 10, 110⟩,
  ⟨191, 178, 5, 10, 118⟩,
  ⟨191, 180, 5, 10, 118⟩,
  ⟨192, 64, 10, 10, 20⟩,
  ⟨192, 128, 10, 10, 20⟩,
  ⟨192, 192, 0, 10, 20⟩,
  ⟨193, 1, 10, 10, 30⟩,
  ⟨193, 64, 10, 10, 30⟩,
  ⟨193, 65, 10, 10, 40⟩,
  ⟨193, 128, 10, 10, 30⟩,
  ⟨193, 129, 10, 10, 40⟩,
  ⟨193, 192, 8, 10, 40⟩,
  ⟨193, 193, 0, 10, 30⟩,
  ⟨194, 2, 10, 10, 30⟩,
  ⟨194, 64, 10, 10, 30⟩,
  ⟨194, 66, 10, 10, 40⟩,
  ⟨194, 128, 10, 10, 30⟩,
  ⟨194, 130, 10, 10, 40⟩,
  ⟨194, 192, 8, 10, 40⟩,
  ⟨194, 194, 0, 10, 30⟩,
  ⟨195, 1, 10, 10, 40⟩,
  ⟨195, 2, 10, 10, 40⟩,
  ⟨195, 64, 10, 10, 40⟩,
  ⟨195, 65, 10, 10, 60⟩,
  ⟨195, 66, 10, 10, 60⟩,
  ⟨195, 128, 10, 10, 40⟩,
  ⟨195, 129, 10, 10, 60⟩,
  ⟨195, 130, 10, 10, 60⟩,
  ⟨195, 192, 8, 10, 60⟩,
  ⟨195, 193, 8, 10, 58⟩,
  ⟨195, 194, 8, 10, 58⟩,
  ⟨196, 4, 10, 10, 30⟩,
  ⟨196, 64, 10, 10, 30⟩,
  ⟨196, 68, 10, 10, 40⟩,
  ⟨196, 128, 10, 10, 30⟩,
  ⟨196, 132, 10, 10, 40⟩,
  ⟨196, 192, 8, 10, 40⟩,
  ⟨196, 196, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L5Range191Keys : erdos1011PriceS10A5L5Range191Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range191Domain 191 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range191Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range191Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range191 {R J : Nat}
    (hR : 191 ≤ R ∧ R < 197) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range191Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range191Keys erdos1011PriceS10A5L5Range191Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range191

import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range136Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range136Table : List Erdos1011PriceWitness := [
  ⟨136, 8, 10, 10, 20⟩,
  ⟨136, 128, 10, 10, 20⟩,
  ⟨136, 136, 0, 10, 20⟩,
  ⟨137, 1, 10, 10, 30⟩,
  ⟨137, 8, 10, 10, 30⟩,
  ⟨137, 9, 10, 10, 40⟩,
  ⟨137, 128, 10, 10, 30⟩,
  ⟨137, 129, 10, 10, 40⟩,
  ⟨137, 136, 10, 10, 40⟩,
  ⟨137, 137, 0, 10, 30⟩,
  ⟨138, 2, 10, 10, 30⟩,
  ⟨138, 8, 10, 10, 30⟩,
  ⟨138, 10, 10, 10, 40⟩,
  ⟨138, 128, 10, 10, 30⟩,
  ⟨138, 130, 10, 10, 40⟩,
  ⟨138, 136, 10, 10, 40⟩,
  ⟨138, 138, 0, 10, 30⟩,
  ⟨139, 1, 10, 10, 40⟩,
  ⟨139, 2, 10, 10, 40⟩,
  ⟨139, 8, 10, 8, 40⟩,
  ⟨139, 9, 10, 10, 60⟩,
  ⟨139, 10, 10, 10, 60⟩,
  ⟨139, 128, 10, 10, 40⟩,
  ⟨139, 129, 10, 10, 60⟩,
  ⟨139, 130, 10, 10, 60⟩,
  ⟨139, 136, 10, 10, 60⟩,
  ⟨139, 137, 10, 10, 60⟩,
  ⟨139, 138, 10, 10, 60⟩,
  ⟨140, 4, 10, 10, 30⟩,
  ⟨140, 8, 10, 10, 30⟩,
  ⟨140, 128, 10, 10, 30⟩,
  ⟨140, 132, 10, 10, 40⟩,
  ⟨140, 136, 10, 10, 40⟩,
  ⟨141, 1, 10, 8, 40⟩,
  ⟨141, 4, 10, 10, 40⟩,
  ⟨141, 5, 10, 10, 60⟩,
  ⟨141, 8, 10, 10, 40⟩,
  ⟨141, 9, 10, 10, 60⟩,
  ⟨141, 128, 10, 10, 40⟩,
  ⟨141, 129, 10, 10, 60⟩,
  ⟨141, 132, 10, 10, 60⟩,
  ⟨141, 133, 10, 10, 60⟩,
  ⟨141, 136, 10, 10, 60⟩,
  ⟨141, 137, 10, 10, 60⟩,
  ⟨142, 2, 10, 10, 40⟩,
  ⟨142, 4, 10, 10, 40⟩,
  ⟨142, 8, 10, 10, 40⟩,
  ⟨142, 10, 10, 10, 60⟩,
  ⟨142, 128, 10, 10, 40⟩,
  ⟨142, 130, 10, 10, 60⟩,
  ⟨142, 132, 10, 10, 60⟩,
  ⟨142, 136, 10, 10, 60⟩,
  ⟨142, 138, 10, 10, 60⟩,
  ⟨143, 1, 10, 8, 50⟩,
  ⟨143, 2, 10, 10, 50⟩,
  ⟨143, 4, 10, 10, 50⟩,
  ⟨143, 5, 10, 10, 80⟩,
  ⟨143, 8, 10, 8, 50⟩,
  ⟨143, 9, 10, 10, 80⟩,
  ⟨143, 10, 10, 10, 80⟩,
  ⟨143, 128, 10, 10, 50⟩,
  ⟨143, 129, 10, 10, 80⟩,
  ⟨143, 130, 10, 10, 80⟩,
  ⟨143, 132, 10, 10, 80⟩,
  ⟨143, 133, 8, 10, 90⟩,
  ⟨143, 136, 10, 10, 80⟩,
  ⟨143, 137, 10, 10, 90⟩,
  ⟨143, 138, 8, 10, 90⟩,
  ⟨144, 16, 10, 10, 20⟩,
  ⟨144, 128, 10, 10, 20⟩,
  ⟨144, 144, 0, 10, 20⟩,
  ⟨145, 1, 10, 10, 30⟩,
  ⟨145, 16, 10, 10, 30⟩,
  ⟨145, 128, 10, 10, 30⟩,
  ⟨145, 129, 10, 10, 40⟩,
  ⟨145, 144, 10, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range136Keys : erdos1011PriceS10A5L5Range136Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range136Domain 136 10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range136Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range136Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range136 {R J : Nat}
    (hR : 136 ≤ R ∧ R < 146) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range136Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range136Keys erdos1011PriceS10A5L5Range136Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range136

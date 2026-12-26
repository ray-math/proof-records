import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range0Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range0Table : List Erdos1011PriceWitness := [
  ⟨1, 1, 0, 10, 10⟩,
  ⟨2, 2, 0, 10, 10⟩,
  ⟨3, 1, 10, 10, 20⟩,
  ⟨3, 2, 10, 10, 20⟩,
  ⟨4, 4, 0, 10, 10⟩,
  ⟨5, 1, 10, 10, 20⟩,
  ⟨5, 4, 10, 10, 20⟩,
  ⟨5, 5, 0, 10, 20⟩,
  ⟨6, 2, 10, 10, 20⟩,
  ⟨6, 4, 10, 10, 20⟩,
  ⟨7, 1, 10, 10, 30⟩,
  ⟨7, 2, 10, 10, 30⟩,
  ⟨7, 4, 10, 10, 30⟩,
  ⟨7, 5, 10, 10, 40⟩,
  ⟨8, 8, 0, 10, 10⟩,
  ⟨9, 1, 10, 10, 20⟩,
  ⟨9, 8, 10, 10, 20⟩,
  ⟨9, 9, 0, 10, 20⟩,
  ⟨10, 2, 10, 10, 20⟩,
  ⟨10, 8, 10, 10, 20⟩,
  ⟨10, 10, 0, 10, 20⟩,
  ⟨11, 1, 10, 10, 30⟩,
  ⟨11, 2, 10, 10, 30⟩,
  ⟨11, 8, 10, 10, 30⟩,
  ⟨11, 9, 10, 10, 40⟩,
  ⟨11, 10, 10, 10, 40⟩,
  ⟨12, 4, 10, 10, 20⟩,
  ⟨12, 8, 10, 10, 20⟩,
  ⟨13, 1, 10, 10, 30⟩,
  ⟨13, 4, 10, 10, 30⟩,
  ⟨13, 5, 10, 10, 40⟩,
  ⟨13, 8, 10, 10, 30⟩,
  ⟨13, 9, 10, 10, 40⟩,
  ⟨14, 2, 10, 10, 30⟩,
  ⟨14, 4, 10, 10, 30⟩,
  ⟨14, 8, 10, 10, 30⟩,
  ⟨14, 10, 10, 10, 40⟩,
  ⟨15, 1, 10, 10, 40⟩,
  ⟨15, 2, 10, 10, 40⟩,
  ⟨15, 4, 10, 10, 40⟩,
  ⟨15, 5, 10, 10, 60⟩,
  ⟨15, 8, 10, 10, 40⟩,
  ⟨15, 9, 10, 10, 60⟩,
  ⟨15, 10, 10, 10, 60⟩]

theorem erdos1011PriceS10A5L5Range0Keys : erdos1011PriceS10A5L5Range0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range0Domain 0 16 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 16) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range0Keys erdos1011PriceS10A5L5Range0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range0

import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range238Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range238Table : List Erdos1011PriceWitness := [
  ⟨238, 2, 8, 6, 48⟩,
  ⟨238, 4, 8, 8, 48⟩,
  ⟨238, 8, 8, 6, 48⟩,
  ⟨238, 10, 6, 8, 80⟩,
  ⟨238, 32, 8, 8, 48⟩,
  ⟨238, 34, 6, 8, 80⟩,
  ⟨238, 36, 6, 8, 80⟩,
  ⟨238, 40, 6, 8, 80⟩,
  ⟨238, 42, 6, 8, 96⟩,
  ⟨238, 64, 8, 8, 48⟩,
  ⟨238, 66, 6, 8, 80⟩,
  ⟨238, 68, 6, 8, 80⟩,
  ⟨238, 72, 6, 8, 80⟩,
  ⟨238, 74, 6, 8, 96⟩,
  ⟨238, 96, 6, 8, 80⟩,
  ⟨238, 98, 6, 10, 94⟩,
  ⟨238, 100, 6, 10, 92⟩,
  ⟨238, 104, 6, 10, 94⟩,
  ⟨238, 106, 6, 10, 96⟩,
  ⟨238, 128, 8, 8, 48⟩,
  ⟨238, 130, 6, 8, 80⟩,
  ⟨238, 132, 6, 8, 80⟩,
  ⟨238, 136, 6, 8, 80⟩,
  ⟨238, 138, 6, 8, 96⟩,
  ⟨238, 160, 6, 8, 80⟩,
  ⟨238, 162, 6, 10, 94⟩,
  ⟨238, 164, 6, 10, 92⟩,
  ⟨238, 168, 6, 10, 94⟩,
  ⟨238, 170, 6, 10, 96⟩,
  ⟨238, 192, 6, 8, 80⟩,
  ⟨238, 194, 6, 10, 94⟩,
  ⟨238, 196, 6, 10, 92⟩,
  ⟨238, 200, 6, 10, 94⟩,
  ⟨238, 202, 6, 10, 96⟩,
  ⟨238, 224, 6, 10, 92⟩,
  ⟨238, 226, 6, 10, 94⟩,
  ⟨238, 228, 4, 10, 92⟩,
  ⟨238, 232, 6, 10, 94⟩,
  ⟨238, 234, 6, 10, 84⟩]

theorem erdos1011PriceS10A5L5Range238Keys : erdos1011PriceS10A5L5Range238Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range238Domain 238 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range238Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range238Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range238 {R J : Nat}
    (hR : 238 ≤ R ∧ R < 239) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range238Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range238Keys erdos1011PriceS10A5L5Range238Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range238

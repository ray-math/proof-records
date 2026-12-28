import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange183Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange183Table : List Erdos1011PriceWitness := [
  ⟨183, 1, 8, 6, 52⟩,
  ⟨183, 2, 8, 8, 52⟩,
  ⟨183, 4, 8, 6, 52⟩,
  ⟨183, 5, 8, 8, 84⟩,
  ⟨183, 16, 8, 6, 52⟩,
  ⟨183, 17, 8, 8, 84⟩,
  ⟨183, 18, 6, 8, 86⟩,
  ⟨183, 20, 8, 8, 86⟩,
  ⟨183, 21, 8, 8, 104⟩,
  ⟨183, 32, 8, 6, 52⟩,
  ⟨183, 33, 8, 8, 86⟩,
  ⟨183, 34, 6, 8, 86⟩,
  ⟨183, 36, 8, 8, 84⟩,
  ⟨183, 37, 8, 8, 104⟩,
  ⟨183, 128, 8, 8, 52⟩,
  ⟨183, 129, 6, 8, 86⟩,
  ⟨183, 130, 6, 10, 78⟩,
  ⟨183, 132, 6, 8, 86⟩,
  ⟨183, 133, 6, 10, 100⟩,
  ⟨183, 144, 6, 8, 86⟩,
  ⟨183, 145, 6, 10, 100⟩,
  ⟨183, 146, 6, 10, 94⟩,
  ⟨183, 148, 6, 10, 102⟩,
  ⟨183, 149, 6, 10, 106⟩,
  ⟨183, 160, 6, 8, 86⟩,
  ⟨183, 161, 6, 10, 102⟩,
  ⟨183, 162, 6, 10, 94⟩,
  ⟨183, 164, 6, 10, 100⟩,
  ⟨183, 165, 6, 10, 106⟩,
  ⟨184, 8, 10, 8, 40⟩,
  ⟨184, 16, 10, 10, 40⟩,
  ⟨184, 32, 10, 8, 40⟩,
  ⟨184, 40, 10, 10, 60⟩,
  ⟨184, 128, 10, 10, 40⟩,
  ⟨184, 136, 8, 10, 62⟩,
  ⟨184, 144, 8, 12, 60⟩,
  ⟨184, 160, 8, 10, 62⟩,
  ⟨184, 168, 8, 12, 66⟩,
  ⟨185, 1, 10, 6, 48⟩,
  ⟨185, 8, 8, 8, 50⟩,
  ⟨185, 9, 8, 8, 74⟩,
  ⟨185, 16, 8, 10, 48⟩,
  ⟨185, 17, 8, 10, 74⟩,
  ⟨185, 32, 10, 8, 48⟩,
  ⟨185, 33, 8, 8, 76⟩,
  ⟨185, 40, 8, 8, 76⟩,
  ⟨185, 41, 8, 10, 86⟩,
  ⟨185, 128, 8, 10, 48⟩,
  ⟨185, 129, 8, 10, 74⟩,
  ⟨185, 136, 8, 10, 74⟩,
  ⟨185, 137, 8, 10, 84⟩,
  ⟨185, 144, 8, 10, 74⟩,
  ⟨185, 145, 8, 10, 86⟩,
  ⟨185, 160, 8, 10, 74⟩,
  ⟨185, 161, 8, 10, 86⟩,
  ⟨185, 168, 8, 10, 86⟩,
  ⟨185, 169, 8, 10, 84⟩,
  ⟨186, 2, 10, 6, 48⟩,
  ⟨186, 8, 10, 8, 48⟩,
  ⟨186, 10, 8, 8, 76⟩,
  ⟨186, 16, 8, 10, 48⟩,
  ⟨186, 18, 8, 10, 74⟩,
  ⟨186, 32, 8, 8, 50⟩,
  ⟨186, 34, 8, 8, 74⟩,
  ⟨186, 40, 8, 8, 76⟩,
  ⟨186, 42, 8, 10, 86⟩,
  ⟨186, 128, 8, 10, 48⟩,
  ⟨186, 130, 8, 10, 74⟩,
  ⟨186, 136, 8, 10, 74⟩,
  ⟨186, 138, 8, 10, 86⟩,
  ⟨186, 144, 8, 10, 74⟩,
  ⟨186, 146, 8, 10, 86⟩,
  ⟨186, 160, 8, 10, 74⟩,
  ⟨186, 162, 8, 10, 84⟩,
  ⟨186, 168, 8, 10, 86⟩,
  ⟨186, 170, 8, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange183Keys : erdos1011PriceS10A6L7EdgeRange183Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange183Domain 183 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange183Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange183Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange183 {R J : Nat}
    (hR : 183 ≤ R ∧ R < 187) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange183Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange183Keys erdos1011PriceS10A6L7EdgeRange183Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange183

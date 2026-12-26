import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange231Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange231Table : List Erdos1011PriceWitness := [
  ⟨231, 1, 8, 8, 48⟩,
  ⟨231, 2, 8, 8, 48⟩,
  ⟨231, 4, 8, 6, 48⟩,
  ⟨231, 5, 6, 8, 80⟩,
  ⟨231, 32, 8, 6, 48⟩,
  ⟨231, 33, 6, 8, 80⟩,
  ⟨231, 34, 6, 8, 80⟩,
  ⟨231, 36, 6, 8, 80⟩,
  ⟨231, 37, 6, 8, 96⟩,
  ⟨231, 64, 8, 8, 48⟩,
  ⟨231, 66, 6, 8, 80⟩,
  ⟨231, 68, 6, 8, 80⟩,
  ⟨231, 128, 8, 8, 48⟩,
  ⟨231, 129, 6, 8, 80⟩,
  ⟨231, 130, 6, 8, 80⟩,
  ⟨231, 132, 6, 8, 80⟩,
  ⟨231, 133, 6, 10, 96⟩,
  ⟨231, 160, 6, 8, 80⟩,
  ⟨231, 161, 6, 10, 96⟩,
  ⟨231, 162, 6, 10, 96⟩,
  ⟨231, 164, 6, 8, 96⟩,
  ⟨231, 165, 6, 10, 102⟩,
  ⟨231, 192, 6, 8, 80⟩,
  ⟨231, 194, 6, 10, 96⟩,
  ⟨231, 196, 6, 10, 96⟩,
  ⟨232, 8, 10, 8, 40⟩,
  ⟨232, 32, 10, 8, 42⟩,
  ⟨232, 40, 10, 10, 62⟩,
  ⟨232, 64, 10, 10, 42⟩,
  ⟨232, 72, 10, 10, 62⟩,
  ⟨232, 128, 8, 10, 42⟩,
  ⟨232, 136, 8, 10, 60⟩,
  ⟨232, 160, 8, 10, 60⟩,
  ⟨232, 168, 8, 12, 64⟩,
  ⟨232, 192, 8, 12, 58⟩,
  ⟨232, 200, 8, 12, 62⟩,
  ⟨233, 1, 8, 8, 50⟩,
  ⟨233, 8, 10, 6, 48⟩,
  ⟨233, 9, 8, 8, 74⟩,
  ⟨233, 32, 10, 8, 48⟩,
  ⟨233, 33, 8, 8, 76⟩,
  ⟨233, 40, 8, 8, 76⟩,
  ⟨233, 41, 8, 10, 86⟩,
  ⟨233, 64, 8, 10, 48⟩,
  ⟨233, 72, 8, 10, 74⟩,
  ⟨233, 128, 8, 10, 48⟩,
  ⟨233, 129, 8, 10, 74⟩,
  ⟨233, 136, 8, 10, 74⟩,
  ⟨233, 137, 8, 10, 84⟩,
  ⟨233, 160, 8, 10, 74⟩,
  ⟨233, 161, 8, 10, 86⟩,
  ⟨233, 168, 8, 10, 86⟩,
  ⟨233, 169, 8, 10, 84⟩,
  ⟨233, 192, 8, 10, 74⟩,
  ⟨233, 200, 8, 10, 86⟩,
  ⟨234, 2, 10, 6, 50⟩,
  ⟨234, 8, 10, 6, 50⟩,
  ⟨234, 10, 10, 8, 78⟩,
  ⟨234, 32, 10, 8, 52⟩,
  ⟨234, 34, 10, 8, 80⟩,
  ⟨234, 40, 10, 8, 82⟩,
  ⟨234, 42, 10, 8, 92⟩,
  ⟨234, 64, 10, 8, 52⟩,
  ⟨234, 66, 10, 8, 82⟩,
  ⟨234, 72, 10, 8, 80⟩,
  ⟨234, 74, 10, 8, 92⟩,
  ⟨234, 128, 8, 10, 48⟩,
  ⟨234, 130, 8, 10, 74⟩,
  ⟨234, 136, 8, 10, 74⟩,
  ⟨234, 138, 8, 10, 84⟩,
  ⟨234, 160, 8, 10, 74⟩,
  ⟨234, 162, 6, 10, 84⟩,
  ⟨234, 168, 6, 10, 86⟩,
  ⟨234, 170, 8, 10, 82⟩,
  ⟨234, 192, 8, 10, 74⟩,
  ⟨234, 194, 6, 10, 86⟩,
  ⟨234, 200, 6, 10, 84⟩,
  ⟨234, 202, 8, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange231Keys : erdos1011PriceS10A6L7EdgeRange231Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange231Domain 231 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange231Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange231Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange231 {R J : Nat}
    (hR : 231 ≤ R ∧ R < 235) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange231Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange231Keys erdos1011PriceS10A6L7EdgeRange231Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange231

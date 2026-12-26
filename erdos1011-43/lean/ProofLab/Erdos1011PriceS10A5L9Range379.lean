import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range379Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range379Table : List Erdos1011PriceWitness := [
  ⟨379, 1, 6, 6, 48⟩,
  ⟨379, 2, 6, 4, 48⟩,
  ⟨379, 8, 6, 4, 48⟩,
  ⟨379, 9, 6, 6, 80⟩,
  ⟨379, 10, 6, 6, 80⟩,
  ⟨379, 16, 6, 6, 48⟩,
  ⟨379, 17, 4, 8, 76⟩,
  ⟨379, 18, 6, 6, 80⟩,
  ⟨379, 32, 6, 6, 48⟩,
  ⟨379, 33, 4, 8, 76⟩,
  ⟨379, 34, 6, 6, 80⟩,
  ⟨379, 40, 6, 6, 80⟩,
  ⟨379, 41, 4, 8, 92⟩,
  ⟨379, 42, 4, 8, 100⟩,
  ⟨379, 64, 6, 4, 48⟩,
  ⟨379, 65, 6, 6, 80⟩,
  ⟨379, 66, 6, 6, 78⟩,
  ⟨379, 72, 6, 6, 78⟩,
  ⟨379, 73, 4, 8, 96⟩,
  ⟨379, 74, 6, 6, 100⟩,
  ⟨379, 80, 6, 6, 80⟩,
  ⟨379, 81, 4, 8, 92⟩,
  ⟨379, 82, 4, 8, 98⟩,
  ⟨379, 256, 6, 4, 48⟩,
  ⟨379, 258, 6, 6, 78⟩,
  ⟨379, 264, 6, 6, 78⟩,
  ⟨379, 266, 6, 6, 100⟩,
  ⟨379, 272, 6, 6, 80⟩,
  ⟨379, 274, 4, 8, 98⟩,
  ⟨379, 288, 6, 6, 80⟩,
  ⟨379, 290, 4, 8, 98⟩,
  ⟨379, 296, 4, 8, 98⟩,
  ⟨379, 298, 4, 8, 108⟩,
  ⟨379, 320, 6, 6, 80⟩,
  ⟨379, 322, 6, 6, 100⟩,
  ⟨379, 328, 6, 6, 100⟩,
  ⟨379, 330, 5, 8, 112⟩,
  ⟨379, 336, 4, 8, 100⟩,
  ⟨379, 338, 4, 8, 108⟩,
  ⟨380, 4, 8, 6, 48⟩,
  ⟨380, 8, 6, 8, 48⟩,
  ⟨380, 16, 6, 8, 48⟩,
  ⟨380, 20, 6, 8, 74⟩,
  ⟨380, 32, 6, 8, 48⟩,
  ⟨380, 36, 6, 8, 74⟩,
  ⟨380, 40, 6, 8, 74⟩,
  ⟨380, 64, 8, 6, 46⟩,
  ⟨380, 68, 6, 6, 76⟩,
  ⟨380, 72, 6, 8, 74⟩,
  ⟨380, 80, 6, 8, 74⟩,
  ⟨380, 84, 6, 8, 90⟩,
  ⟨380, 256, 8, 4, 46⟩,
  ⟨380, 260, 6, 6, 74⟩,
  ⟨380, 264, 6, 8, 74⟩,
  ⟨380, 272, 6, 8, 74⟩,
  ⟨380, 276, 6, 8, 88⟩,
  ⟨380, 288, 6, 8, 74⟩,
  ⟨380, 292, 6, 8, 88⟩,
  ⟨380, 296, 6, 8, 90⟩,
  ⟨380, 320, 6, 6, 76⟩,
  ⟨380, 324, 6, 8, 90⟩,
  ⟨380, 328, 6, 8, 90⟩,
  ⟨380, 336, 6, 8, 90⟩,
  ⟨380, 340, 6, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range379Keys : erdos1011PriceS10A5L9Range379Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range379Domain 379 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range379Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range379Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range379 {R J : Nat}
    (hR : 379 ≤ R ∧ R < 381) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range379Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range379Keys erdos1011PriceS10A5L9Range379Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range379

import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range379Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range379Table : List Erdos1011PriceWitness := [
  ⟨379, 1, 6, 6, 52⟩,
  ⟨379, 2, 6, 4, 52⟩,
  ⟨379, 8, 6, 4, 52⟩,
  ⟨379, 9, 6, 6, 84⟩,
  ⟨379, 10, 6, 6, 84⟩,
  ⟨379, 16, 6, 6, 52⟩,
  ⟨379, 17, 6, 8, 82⟩,
  ⟨379, 18, 6, 6, 84⟩,
  ⟨379, 32, 6, 6, 52⟩,
  ⟨379, 33, 6, 8, 82⟩,
  ⟨379, 34, 6, 6, 84⟩,
  ⟨379, 40, 6, 6, 84⟩,
  ⟨379, 41, 6, 8, 102⟩,
  ⟨379, 42, 6, 8, 104⟩,
  ⟨379, 64, 6, 6, 52⟩,
  ⟨379, 66, 6, 6, 84⟩,
  ⟨379, 72, 6, 6, 84⟩,
  ⟨379, 74, 6, 8, 104⟩,
  ⟨379, 80, 6, 8, 82⟩,
  ⟨379, 82, 6, 8, 102⟩,
  ⟨379, 256, 6, 6, 52⟩,
  ⟨379, 257, 6, 8, 82⟩,
  ⟨379, 258, 6, 6, 84⟩,
  ⟨379, 264, 6, 6, 84⟩,
  ⟨379, 265, 6, 8, 102⟩,
  ⟨379, 266, 6, 8, 104⟩,
  ⟨379, 272, 6, 8, 82⟩,
  ⟨379, 273, 4, 8, 96⟩,
  ⟨379, 274, 6, 8, 102⟩,
  ⟨379, 288, 6, 8, 82⟩,
  ⟨379, 289, 4, 8, 96⟩,
  ⟨379, 290, 6, 8, 102⟩,
  ⟨379, 296, 6, 8, 102⟩,
  ⟨379, 297, 4, 8, 102⟩,
  ⟨379, 298, 4, 8, 110⟩,
  ⟨379, 320, 6, 8, 82⟩,
  ⟨379, 322, 6, 8, 102⟩,
  ⟨379, 328, 6, 8, 102⟩,
  ⟨379, 330, 4, 8, 110⟩,
  ⟨379, 336, 4, 8, 96⟩,
  ⟨379, 338, 4, 8, 102⟩,
  ⟨380, 4, 8, 6, 48⟩,
  ⟨380, 8, 8, 8, 48⟩,
  ⟨380, 16, 8, 8, 48⟩,
  ⟨380, 20, 6, 8, 78⟩,
  ⟨380, 32, 8, 8, 48⟩,
  ⟨380, 36, 6, 8, 78⟩,
  ⟨380, 40, 6, 8, 76⟩,
  ⟨380, 64, 8, 6, 48⟩,
  ⟨380, 68, 6, 8, 80⟩,
  ⟨380, 72, 6, 8, 78⟩,
  ⟨380, 80, 6, 8, 78⟩,
  ⟨380, 84, 6, 8, 90⟩,
  ⟨380, 256, 8, 8, 48⟩,
  ⟨380, 260, 6, 8, 78⟩,
  ⟨380, 264, 6, 8, 76⟩,
  ⟨380, 272, 6, 8, 76⟩,
  ⟨380, 276, 6, 8, 88⟩,
  ⟨380, 288, 6, 8, 76⟩,
  ⟨380, 292, 6, 8, 88⟩,
  ⟨380, 296, 6, 8, 86⟩,
  ⟨380, 320, 6, 8, 78⟩,
  ⟨380, 324, 6, 8, 90⟩,
  ⟨380, 328, 6, 8, 88⟩,
  ⟨380, 336, 6, 8, 88⟩,
  ⟨380, 340, 6, 8, 88⟩]

theorem erdos1011PriceS10A4L7Range379Keys : erdos1011PriceS10A4L7Range379Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range379Domain 379 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range379Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range379Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range379 {R J : Nat}
    (hR : 379 ≤ R ∧ R < 381) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range379Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range379Keys erdos1011PriceS10A4L7Range379Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range379

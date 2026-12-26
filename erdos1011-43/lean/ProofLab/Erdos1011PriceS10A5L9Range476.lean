import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range476Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range476Table : List Erdos1011PriceWitness := [
  ⟨476, 4, 6, 6, 48⟩,
  ⟨476, 8, 6, 8, 46⟩,
  ⟨476, 16, 8, 6, 46⟩,
  ⟨476, 20, 6, 6, 74⟩,
  ⟨476, 64, 8, 6, 46⟩,
  ⟨476, 68, 6, 6, 74⟩,
  ⟨476, 72, 6, 8, 72⟩,
  ⟨476, 80, 6, 6, 76⟩,
  ⟨476, 84, 6, 8, 90⟩,
  ⟨476, 128, 6, 8, 46⟩,
  ⟨476, 132, 6, 8, 72⟩,
  ⟨476, 136, 6, 8, 72⟩,
  ⟨476, 144, 6, 8, 72⟩,
  ⟨476, 148, 6, 8, 88⟩,
  ⟨476, 256, 6, 6, 48⟩,
  ⟨476, 260, 6, 8, 72⟩,
  ⟨476, 264, 6, 8, 72⟩,
  ⟨476, 272, 6, 6, 74⟩,
  ⟨476, 276, 6, 8, 86⟩,
  ⟨476, 320, 6, 6, 74⟩,
  ⟨476, 324, 6, 8, 86⟩,
  ⟨476, 328, 6, 8, 88⟩,
  ⟨476, 336, 6, 8, 90⟩,
  ⟨476, 340, 6, 8, 94⟩,
  ⟨477, 1, 6, 4, 48⟩,
  ⟨477, 4, 6, 4, 48⟩,
  ⟨477, 5, 6, 6, 80⟩,
  ⟨477, 8, 6, 6, 48⟩,
  ⟨477, 9, 6, 6, 80⟩,
  ⟨477, 16, 6, 4, 48⟩,
  ⟨477, 17, 6, 6, 78⟩,
  ⟨477, 20, 6, 6, 78⟩,
  ⟨477, 21, 6, 6, 100⟩,
  ⟨477, 64, 6, 4, 48⟩,
  ⟨477, 65, 6, 6, 78⟩,
  ⟨477, 68, 6, 6, 78⟩,
  ⟨477, 69, 6, 6, 100⟩,
  ⟨477, 72, 6, 6, 80⟩,
  ⟨477, 73, 4, 8, 96⟩,
  ⟨477, 80, 6, 6, 80⟩,
  ⟨477, 81, 6, 6, 100⟩,
  ⟨477, 84, 6, 6, 100⟩,
  ⟨477, 85, 5, 8, 112⟩,
  ⟨477, 128, 6, 6, 48⟩,
  ⟨477, 129, 6, 6, 80⟩,
  ⟨477, 132, 6, 6, 80⟩,
  ⟨477, 133, 4, 8, 100⟩,
  ⟨477, 136, 4, 8, 76⟩,
  ⟨477, 137, 4, 8, 92⟩,
  ⟨477, 144, 6, 6, 80⟩,
  ⟨477, 145, 4, 8, 98⟩,
  ⟨477, 148, 4, 8, 98⟩,
  ⟨477, 149, 4, 8, 108⟩,
  ⟨477, 256, 6, 6, 48⟩,
  ⟨477, 260, 6, 6, 80⟩,
  ⟨477, 264, 4, 8, 76⟩,
  ⟨477, 272, 6, 6, 80⟩,
  ⟨477, 276, 4, 8, 98⟩,
  ⟨477, 320, 6, 6, 80⟩,
  ⟨477, 324, 4, 8, 98⟩,
  ⟨477, 328, 4, 8, 92⟩,
  ⟨477, 336, 4, 8, 100⟩,
  ⟨477, 340, 4, 8, 108⟩]

theorem erdos1011PriceS10A5L9Range476Keys : erdos1011PriceS10A5L9Range476Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range476Domain 476 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range476Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range476Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range476 {R J : Nat}
    (hR : 476 ≤ R ∧ R < 478) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range476Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range476Keys erdos1011PriceS10A5L9Range476Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range476

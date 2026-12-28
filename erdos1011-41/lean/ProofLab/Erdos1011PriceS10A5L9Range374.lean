import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range374Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range374Table : List Erdos1011PriceWitness := [
  ⟨374, 2, 8, 6, 50⟩,
  ⟨374, 4, 8, 6, 50⟩,
  ⟨374, 16, 8, 6, 50⟩,
  ⟨374, 18, 6, 8, 80⟩,
  ⟨374, 20, 6, 8, 82⟩,
  ⟨374, 32, 6, 8, 48⟩,
  ⟨374, 34, 6, 8, 74⟩,
  ⟨374, 36, 6, 8, 74⟩,
  ⟨374, 64, 8, 6, 50⟩,
  ⟨374, 66, 6, 8, 80⟩,
  ⟨374, 68, 6, 8, 80⟩,
  ⟨374, 80, 6, 8, 80⟩,
  ⟨374, 82, 6, 8, 92⟩,
  ⟨374, 84, 6, 8, 96⟩,
  ⟨374, 256, 8, 4, 48⟩,
  ⟨374, 258, 6, 6, 82⟩,
  ⟨374, 260, 6, 6, 80⟩,
  ⟨374, 272, 6, 6, 80⟩,
  ⟨374, 274, 6, 8, 94⟩,
  ⟨374, 276, 6, 8, 96⟩,
  ⟨374, 288, 6, 8, 74⟩,
  ⟨374, 290, 6, 8, 90⟩,
  ⟨374, 292, 6, 8, 88⟩,
  ⟨374, 320, 6, 6, 82⟩,
  ⟨374, 322, 6, 8, 96⟩,
  ⟨374, 324, 6, 8, 94⟩,
  ⟨374, 336, 6, 8, 94⟩,
  ⟨374, 338, 6, 8, 98⟩,
  ⟨374, 340, 6, 8, 100⟩,
  ⟨375, 1, 6, 6, 48⟩,
  ⟨375, 2, 6, 6, 48⟩,
  ⟨375, 4, 6, 4, 48⟩,
  ⟨375, 5, 6, 6, 80⟩,
  ⟨375, 16, 6, 4, 48⟩,
  ⟨375, 17, 6, 6, 80⟩,
  ⟨375, 18, 6, 6, 80⟩,
  ⟨375, 20, 6, 6, 80⟩,
  ⟨375, 21, 4, 8, 100⟩,
  ⟨375, 32, 6, 6, 48⟩,
  ⟨375, 33, 4, 8, 76⟩,
  ⟨375, 34, 4, 8, 76⟩,
  ⟨375, 36, 6, 6, 80⟩,
  ⟨375, 37, 4, 8, 92⟩,
  ⟨375, 64, 6, 4, 48⟩,
  ⟨375, 65, 6, 6, 80⟩,
  ⟨375, 66, 6, 6, 80⟩,
  ⟨375, 68, 6, 6, 78⟩,
  ⟨375, 69, 4, 8, 98⟩,
  ⟨375, 80, 6, 6, 78⟩,
  ⟨375, 81, 4, 8, 98⟩,
  ⟨375, 82, 4, 8, 98⟩,
  ⟨375, 84, 6, 6, 100⟩,
  ⟨375, 85, 4, 8, 108⟩,
  ⟨375, 256, 6, 4, 48⟩,
  ⟨375, 258, 6, 6, 80⟩,
  ⟨375, 260, 6, 6, 78⟩,
  ⟨375, 272, 6, 6, 78⟩,
  ⟨375, 274, 4, 8, 98⟩,
  ⟨375, 276, 6, 6, 100⟩,
  ⟨375, 288, 6, 6, 80⟩,
  ⟨375, 290, 4, 8, 92⟩,
  ⟨375, 292, 4, 8, 96⟩,
  ⟨375, 320, 6, 6, 80⟩,
  ⟨375, 322, 4, 8, 100⟩,
  ⟨375, 324, 6, 6, 100⟩,
  ⟨375, 336, 6, 6, 100⟩,
  ⟨375, 338, 4, 8, 108⟩,
  ⟨375, 340, 5, 8, 112⟩]

theorem erdos1011PriceS10A5L9Range374Keys : erdos1011PriceS10A5L9Range374Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range374Domain 374 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range374Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range374Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range374 {R J : Nat}
    (hR : 374 ≤ R ∧ R < 376) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range374Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range374Keys erdos1011PriceS10A5L9Range374Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range374

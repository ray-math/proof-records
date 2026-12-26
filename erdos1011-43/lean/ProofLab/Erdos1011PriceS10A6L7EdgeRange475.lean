import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange475Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange475Table : List Erdos1011PriceWitness := [
  ⟨475, 1, 6, 6, 48⟩,
  ⟨475, 2, 6, 4, 48⟩,
  ⟨475, 8, 6, 4, 48⟩,
  ⟨475, 9, 6, 6, 80⟩,
  ⟨475, 10, 6, 6, 80⟩,
  ⟨475, 16, 6, 4, 48⟩,
  ⟨475, 17, 6, 6, 80⟩,
  ⟨475, 18, 6, 6, 78⟩,
  ⟨475, 64, 6, 4, 48⟩,
  ⟨475, 66, 6, 6, 78⟩,
  ⟨475, 72, 6, 6, 78⟩,
  ⟨475, 74, 6, 6, 100⟩,
  ⟨475, 80, 6, 6, 80⟩,
  ⟨475, 82, 6, 6, 100⟩,
  ⟨475, 128, 6, 6, 48⟩,
  ⟨475, 129, 4, 8, 76⟩,
  ⟨475, 130, 6, 6, 80⟩,
  ⟨475, 136, 6, 6, 80⟩,
  ⟨475, 137, 4, 8, 92⟩,
  ⟨475, 138, 4, 8, 100⟩,
  ⟨475, 144, 6, 6, 80⟩,
  ⟨475, 145, 4, 8, 92⟩,
  ⟨475, 146, 4, 8, 98⟩,
  ⟨475, 192, 6, 6, 80⟩,
  ⟨475, 194, 4, 8, 98⟩,
  ⟨475, 200, 4, 8, 98⟩,
  ⟨475, 202, 4, 8, 108⟩,
  ⟨475, 208, 4, 8, 100⟩,
  ⟨475, 210, 4, 8, 108⟩,
  ⟨475, 256, 6, 6, 48⟩,
  ⟨475, 257, 4, 8, 76⟩,
  ⟨475, 258, 6, 6, 80⟩,
  ⟨475, 264, 6, 6, 80⟩,
  ⟨475, 265, 4, 8, 92⟩,
  ⟨475, 266, 4, 8, 100⟩,
  ⟨475, 272, 6, 6, 80⟩,
  ⟨475, 273, 4, 8, 92⟩,
  ⟨475, 274, 4, 8, 98⟩,
  ⟨475, 320, 6, 6, 80⟩,
  ⟨475, 322, 4, 8, 98⟩,
  ⟨475, 328, 4, 8, 98⟩,
  ⟨475, 330, 4, 8, 108⟩,
  ⟨475, 336, 4, 8, 100⟩,
  ⟨475, 338, 4, 8, 108⟩,
  ⟨475, 384, 4, 8, 76⟩,
  ⟨475, 385, 4, 10, 88⟩,
  ⟨475, 386, 4, 8, 92⟩,
  ⟨475, 392, 4, 8, 92⟩,
  ⟨475, 393, 3, 10, 97⟩,
  ⟨475, 394, 4, 10, 104⟩,
  ⟨475, 400, 4, 8, 92⟩,
  ⟨475, 401, 3, 10, 97⟩,
  ⟨475, 402, 4, 8, 102⟩,
  ⟨475, 448, 4, 8, 92⟩,
  ⟨475, 450, 4, 8, 102⟩,
  ⟨475, 456, 4, 8, 102⟩,
  ⟨475, 458, 4, 10, 106⟩,
  ⟨475, 464, 4, 10, 104⟩,
  ⟨475, 466, 4, 10, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange475Keys : erdos1011PriceS10A6L7EdgeRange475Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange475Domain 475 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange475Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange475Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange475 {R J : Nat}
    (hR : 475 ≤ R ∧ R < 476) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange475Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange475Keys erdos1011PriceS10A6L7EdgeRange475Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange475

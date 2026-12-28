import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange494Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange494Table : List Erdos1011PriceWitness := [
  ⟨494, 2, 6, 4, 48⟩,
  ⟨494, 4, 6, 6, 48⟩,
  ⟨494, 8, 6, 4, 48⟩,
  ⟨494, 10, 6, 6, 78⟩,
  ⟨494, 32, 6, 4, 48⟩,
  ⟨494, 34, 6, 6, 78⟩,
  ⟨494, 36, 6, 6, 80⟩,
  ⟨494, 40, 6, 6, 80⟩,
  ⟨494, 42, 6, 6, 100⟩,
  ⟨494, 64, 6, 4, 48⟩,
  ⟨494, 66, 6, 6, 80⟩,
  ⟨494, 68, 6, 6, 80⟩,
  ⟨494, 72, 6, 6, 78⟩,
  ⟨494, 74, 6, 6, 100⟩,
  ⟨494, 128, 6, 6, 48⟩,
  ⟨494, 130, 6, 6, 80⟩,
  ⟨494, 132, 4, 8, 76⟩,
  ⟨494, 136, 6, 6, 80⟩,
  ⟨494, 138, 4, 8, 98⟩,
  ⟨494, 160, 6, 6, 80⟩,
  ⟨494, 162, 4, 8, 98⟩,
  ⟨494, 164, 4, 8, 92⟩,
  ⟨494, 168, 4, 8, 100⟩,
  ⟨494, 170, 4, 8, 108⟩,
  ⟨494, 192, 6, 6, 80⟩,
  ⟨494, 194, 4, 8, 100⟩,
  ⟨494, 196, 4, 8, 92⟩,
  ⟨494, 200, 4, 8, 98⟩,
  ⟨494, 202, 4, 8, 108⟩,
  ⟨494, 256, 6, 6, 48⟩,
  ⟨494, 258, 6, 6, 80⟩,
  ⟨494, 260, 4, 8, 76⟩,
  ⟨494, 264, 6, 6, 80⟩,
  ⟨494, 266, 4, 8, 98⟩,
  ⟨494, 288, 6, 6, 80⟩,
  ⟨494, 290, 4, 8, 98⟩,
  ⟨494, 292, 4, 8, 92⟩,
  ⟨494, 296, 4, 8, 100⟩,
  ⟨494, 298, 4, 8, 108⟩,
  ⟨494, 320, 6, 6, 80⟩,
  ⟨494, 322, 4, 8, 100⟩,
  ⟨494, 324, 4, 8, 92⟩,
  ⟨494, 328, 4, 8, 98⟩,
  ⟨494, 330, 4, 8, 108⟩,
  ⟨494, 384, 4, 8, 76⟩,
  ⟨494, 386, 4, 8, 92⟩,
  ⟨494, 388, 4, 10, 88⟩,
  ⟨494, 392, 4, 8, 92⟩,
  ⟨494, 394, 4, 8, 102⟩,
  ⟨494, 416, 4, 8, 92⟩,
  ⟨494, 418, 4, 8, 102⟩,
  ⟨494, 420, 3, 10, 97⟩,
  ⟨494, 424, 4, 10, 104⟩,
  ⟨494, 426, 4, 10, 106⟩,
  ⟨494, 448, 4, 8, 92⟩,
  ⟨494, 450, 4, 10, 104⟩,
  ⟨494, 452, 3, 10, 97⟩,
  ⟨494, 456, 4, 8, 102⟩,
  ⟨494, 458, 4, 10, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange494Keys : erdos1011PriceS10A6L7EdgeRange494Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange494Domain 494 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange494Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange494Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange494 {R J : Nat}
    (hR : 494 ≤ R ∧ R < 495) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange494Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange494Keys erdos1011PriceS10A6L7EdgeRange494Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange494

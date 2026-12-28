import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange377Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange377Table : List Erdos1011PriceWitness := [
  ⟨377, 1, 8, 6, 48⟩,
  ⟨377, 8, 8, 6, 48⟩,
  ⟨377, 9, 6, 8, 80⟩,
  ⟨377, 16, 8, 8, 48⟩,
  ⟨377, 17, 6, 8, 80⟩,
  ⟨377, 32, 8, 8, 48⟩,
  ⟨377, 33, 6, 8, 80⟩,
  ⟨377, 40, 6, 8, 80⟩,
  ⟨377, 41, 6, 8, 96⟩,
  ⟨377, 64, 8, 8, 48⟩,
  ⟨377, 72, 6, 8, 80⟩,
  ⟨377, 80, 6, 8, 80⟩,
  ⟨377, 256, 8, 8, 48⟩,
  ⟨377, 257, 6, 8, 80⟩,
  ⟨377, 264, 6, 8, 80⟩,
  ⟨377, 265, 6, 8, 96⟩,
  ⟨377, 272, 6, 8, 80⟩,
  ⟨377, 273, 6, 10, 96⟩,
  ⟨377, 288, 6, 8, 80⟩,
  ⟨377, 289, 6, 10, 96⟩,
  ⟨377, 296, 6, 10, 96⟩,
  ⟨377, 297, 6, 10, 102⟩,
  ⟨377, 320, 6, 8, 80⟩,
  ⟨377, 328, 6, 10, 96⟩,
  ⟨377, 336, 6, 10, 96⟩,
  ⟨378, 2, 8, 4, 52⟩,
  ⟨378, 8, 8, 6, 54⟩,
  ⟨378, 10, 8, 6, 86⟩,
  ⟨378, 16, 8, 8, 54⟩,
  ⟨378, 18, 8, 8, 86⟩,
  ⟨378, 32, 8, 8, 54⟩,
  ⟨378, 34, 8, 8, 86⟩,
  ⟨378, 40, 8, 8, 88⟩,
  ⟨378, 42, 8, 8, 106⟩,
  ⟨378, 64, 8, 6, 54⟩,
  ⟨378, 66, 8, 6, 86⟩,
  ⟨378, 72, 8, 8, 86⟩,
  ⟨378, 74, 8, 8, 104⟩,
  ⟨378, 80, 8, 8, 88⟩,
  ⟨378, 82, 8, 8, 106⟩,
  ⟨378, 256, 8, 8, 54⟩,
  ⟨378, 258, 8, 8, 86⟩,
  ⟨378, 264, 8, 8, 88⟩,
  ⟨378, 266, 8, 8, 106⟩,
  ⟨378, 272, 6, 10, 86⟩,
  ⟨378, 274, 6, 10, 102⟩,
  ⟨378, 288, 6, 10, 86⟩,
  ⟨378, 290, 6, 10, 102⟩,
  ⟨378, 296, 6, 10, 102⟩,
  ⟨378, 298, 6, 10, 108⟩,
  ⟨378, 320, 8, 8, 88⟩,
  ⟨378, 322, 8, 8, 106⟩,
  ⟨378, 328, 8, 10, 106⟩,
  ⟨378, 330, 8, 10, 110⟩,
  ⟨378, 336, 6, 10, 102⟩,
  ⟨378, 338, 6, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange377Keys : erdos1011PriceS10A6L7EdgeRange377Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange377Domain 377 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange377Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange377Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange377 {R J : Nat}
    (hR : 377 ≤ R ∧ R < 379) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange377Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange377Keys erdos1011PriceS10A6L7EdgeRange377Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange377

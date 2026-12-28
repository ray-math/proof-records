import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange461Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange461Table : List Erdos1011PriceWitness := [
  ⟨461, 1, 8, 6, 46⟩,
  ⟨461, 4, 8, 6, 46⟩,
  ⟨461, 5, 6, 6, 76⟩,
  ⟨461, 8, 6, 6, 48⟩,
  ⟨461, 9, 6, 6, 74⟩,
  ⟨461, 64, 6, 6, 48⟩,
  ⟨461, 68, 6, 6, 74⟩,
  ⟨461, 72, 6, 8, 72⟩,
  ⟨461, 128, 6, 8, 46⟩,
  ⟨461, 129, 6, 8, 72⟩,
  ⟨461, 132, 6, 8, 72⟩,
  ⟨461, 133, 6, 8, 90⟩,
  ⟨461, 136, 6, 8, 72⟩,
  ⟨461, 137, 6, 8, 88⟩,
  ⟨461, 192, 6, 8, 72⟩,
  ⟨461, 196, 6, 8, 88⟩,
  ⟨461, 200, 6, 8, 88⟩,
  ⟨461, 256, 6, 8, 46⟩,
  ⟨461, 257, 6, 8, 72⟩,
  ⟨461, 260, 6, 8, 72⟩,
  ⟨461, 261, 6, 8, 90⟩,
  ⟨461, 264, 6, 8, 72⟩,
  ⟨461, 265, 6, 8, 88⟩,
  ⟨461, 320, 6, 8, 72⟩,
  ⟨461, 324, 6, 8, 88⟩,
  ⟨461, 328, 6, 8, 88⟩,
  ⟨461, 384, 6, 8, 72⟩,
  ⟨461, 385, 6, 10, 88⟩,
  ⟨461, 388, 6, 10, 88⟩,
  ⟨461, 389, 4, 10, 96⟩,
  ⟨461, 392, 4, 10, 86⟩,
  ⟨461, 393, 4, 10, 90⟩,
  ⟨461, 448, 4, 10, 86⟩,
  ⟨461, 452, 4, 10, 90⟩,
  ⟨461, 456, 4, 10, 86⟩,
  ⟨462, 2, 8, 6, 46⟩,
  ⟨462, 4, 6, 8, 48⟩,
  ⟨462, 8, 8, 6, 48⟩,
  ⟨462, 10, 6, 6, 76⟩,
  ⟨462, 64, 8, 4, 46⟩,
  ⟨462, 66, 6, 6, 76⟩,
  ⟨462, 68, 6, 8, 74⟩,
  ⟨462, 72, 6, 6, 74⟩,
  ⟨462, 74, 6, 8, 90⟩,
  ⟨462, 128, 6, 8, 48⟩,
  ⟨462, 130, 6, 8, 74⟩,
  ⟨462, 132, 6, 8, 74⟩,
  ⟨462, 136, 6, 8, 74⟩,
  ⟨462, 138, 6, 8, 90⟩,
  ⟨462, 192, 6, 8, 74⟩,
  ⟨462, 194, 6, 8, 90⟩,
  ⟨462, 196, 6, 8, 90⟩,
  ⟨462, 200, 6, 8, 88⟩,
  ⟨462, 202, 6, 8, 96⟩,
  ⟨462, 256, 6, 8, 48⟩,
  ⟨462, 258, 6, 8, 74⟩,
  ⟨462, 260, 6, 8, 74⟩,
  ⟨462, 264, 6, 8, 74⟩,
  ⟨462, 266, 6, 8, 90⟩,
  ⟨462, 320, 6, 8, 74⟩,
  ⟨462, 322, 6, 8, 90⟩,
  ⟨462, 324, 6, 8, 90⟩,
  ⟨462, 328, 6, 8, 88⟩,
  ⟨462, 330, 6, 8, 96⟩,
  ⟨462, 384, 6, 8, 74⟩,
  ⟨462, 386, 6, 10, 90⟩,
  ⟨462, 388, 4, 10, 86⟩,
  ⟨462, 392, 6, 10, 90⟩,
  ⟨462, 394, 4, 10, 96⟩,
  ⟨462, 448, 6, 8, 90⟩,
  ⟨462, 450, 6, 10, 96⟩,
  ⟨462, 452, 4, 10, 92⟩,
  ⟨462, 456, 6, 10, 94⟩,
  ⟨462, 458, 6, 10, 92⟩]

theorem erdos1011PriceS10A6L7EdgeRange461Keys : erdos1011PriceS10A6L7EdgeRange461Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange461Domain 461 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange461Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange461Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange461 {R J : Nat}
    (hR : 461 ≤ R ∧ R < 463) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange461Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange461Keys erdos1011PriceS10A6L7EdgeRange461Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange461

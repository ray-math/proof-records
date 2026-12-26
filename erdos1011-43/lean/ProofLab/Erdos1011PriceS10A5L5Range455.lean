import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range455Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range455Table : List Erdos1011PriceWitness := [
  ⟨455, 1, 8, 6, 48⟩,
  ⟨455, 2, 8, 8, 48⟩,
  ⟨455, 4, 8, 6, 48⟩,
  ⟨455, 5, 6, 8, 80⟩,
  ⟨455, 64, 8, 8, 48⟩,
  ⟨455, 65, 6, 8, 80⟩,
  ⟨455, 66, 6, 8, 80⟩,
  ⟨455, 68, 6, 8, 80⟩,
  ⟨455, 69, 6, 8, 96⟩,
  ⟨455, 128, 8, 8, 48⟩,
  ⟨455, 129, 6, 8, 80⟩,
  ⟨455, 130, 6, 8, 80⟩,
  ⟨455, 132, 6, 8, 80⟩,
  ⟨455, 133, 6, 8, 96⟩,
  ⟨455, 192, 6, 8, 80⟩,
  ⟨455, 193, 6, 10, 94⟩,
  ⟨455, 194, 6, 10, 92⟩,
  ⟨455, 196, 6, 10, 94⟩,
  ⟨455, 197, 6, 10, 96⟩,
  ⟨455, 256, 8, 8, 48⟩,
  ⟨455, 257, 6, 8, 80⟩,
  ⟨455, 258, 6, 8, 80⟩,
  ⟨455, 260, 6, 8, 80⟩,
  ⟨455, 261, 6, 8, 96⟩,
  ⟨455, 320, 6, 8, 80⟩,
  ⟨455, 321, 6, 10, 94⟩,
  ⟨455, 322, 6, 10, 92⟩,
  ⟨455, 324, 6, 10, 94⟩,
  ⟨455, 325, 6, 10, 96⟩,
  ⟨455, 384, 6, 8, 80⟩,
  ⟨455, 385, 6, 10, 94⟩,
  ⟨455, 386, 6, 10, 92⟩,
  ⟨455, 388, 6, 10, 94⟩,
  ⟨455, 389, 6, 10, 96⟩,
  ⟨455, 448, 6, 10, 92⟩,
  ⟨455, 449, 6, 10, 94⟩,
  ⟨455, 450, 4, 10, 92⟩,
  ⟨455, 452, 6, 10, 94⟩,
  ⟨455, 453, 6, 10, 84⟩,
  ⟨456, 8, 10, 8, 38⟩,
  ⟨456, 64, 10, 10, 40⟩,
  ⟨456, 72, 10, 10, 60⟩,
  ⟨456, 128, 10, 10, 40⟩,
  ⟨456, 136, 10, 10, 60⟩,
  ⟨456, 192, 8, 10, 58⟩,
  ⟨456, 200, 8, 10, 60⟩,
  ⟨456, 256, 10, 10, 40⟩,
  ⟨456, 264, 10, 10, 60⟩,
  ⟨456, 320, 8, 10, 58⟩,
  ⟨456, 328, 8, 10, 60⟩,
  ⟨456, 384, 8, 10, 58⟩,
  ⟨456, 392, 8, 10, 60⟩,
  ⟨456, 448, 6, 10, 52⟩,
  ⟨456, 456, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range455Keys : erdos1011PriceS10A5L5Range455Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range455Domain 455 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range455Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range455Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range455 {R J : Nat}
    (hR : 455 ≤ R ∧ R < 457) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range455Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range455Keys erdos1011PriceS10A5L5Range455Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range455

import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange462Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange462Table : List Erdos1011PriceWitness := [
  ⟨462, 2, 8, 6, 48⟩,
  ⟨462, 4, 8, 8, 48⟩,
  ⟨462, 8, 8, 6, 48⟩,
  ⟨462, 10, 6, 8, 80⟩,
  ⟨462, 64, 8, 8, 48⟩,
  ⟨462, 66, 6, 8, 80⟩,
  ⟨462, 68, 6, 8, 80⟩,
  ⟨462, 72, 6, 8, 80⟩,
  ⟨462, 74, 6, 8, 96⟩,
  ⟨462, 128, 8, 8, 48⟩,
  ⟨462, 130, 6, 8, 80⟩,
  ⟨462, 132, 6, 8, 80⟩,
  ⟨462, 136, 6, 8, 80⟩,
  ⟨462, 138, 6, 8, 96⟩,
  ⟨462, 192, 6, 8, 80⟩,
  ⟨462, 194, 6, 10, 96⟩,
  ⟨462, 196, 6, 10, 96⟩,
  ⟨462, 200, 6, 10, 96⟩,
  ⟨462, 202, 6, 10, 102⟩,
  ⟨462, 256, 8, 8, 48⟩,
  ⟨462, 258, 6, 8, 80⟩,
  ⟨462, 260, 6, 8, 80⟩,
  ⟨462, 264, 6, 8, 80⟩,
  ⟨462, 266, 6, 8, 96⟩,
  ⟨462, 320, 6, 8, 80⟩,
  ⟨462, 322, 6, 10, 96⟩,
  ⟨462, 324, 6, 10, 96⟩,
  ⟨462, 328, 6, 10, 96⟩,
  ⟨462, 330, 6, 10, 102⟩,
  ⟨462, 384, 6, 8, 80⟩,
  ⟨462, 386, 6, 10, 96⟩,
  ⟨462, 388, 6, 10, 96⟩,
  ⟨462, 392, 6, 10, 96⟩,
  ⟨462, 394, 6, 10, 102⟩,
  ⟨462, 448, 6, 10, 96⟩,
  ⟨462, 450, 6, 12, 104⟩,
  ⟨462, 452, 4, 12, 104⟩,
  ⟨462, 456, 6, 12, 104⟩,
  ⟨462, 458, 6, 12, 100⟩]

theorem erdos1011PriceS10A7L5EdgeRange462Keys : erdos1011PriceS10A7L5EdgeRange462Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange462Domain 462 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange462Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange462Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange462 {R J : Nat}
    (hR : 462 ≤ R ∧ R < 463) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange462Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange462Keys erdos1011PriceS10A7L5EdgeRange462Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange462

import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range349Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range349Table : List Erdos1011PriceWitness := [
  ⟨349, 1, 8, 6, 50⟩,
  ⟨349, 4, 8, 6, 50⟩,
  ⟨349, 5, 6, 8, 82⟩,
  ⟨349, 8, 6, 8, 48⟩,
  ⟨349, 9, 6, 8, 74⟩,
  ⟨349, 16, 8, 6, 50⟩,
  ⟨349, 17, 6, 8, 80⟩,
  ⟨349, 20, 6, 8, 80⟩,
  ⟨349, 21, 6, 8, 96⟩,
  ⟨349, 64, 8, 4, 48⟩,
  ⟨349, 65, 6, 6, 80⟩,
  ⟨349, 68, 6, 6, 80⟩,
  ⟨349, 69, 6, 8, 96⟩,
  ⟨349, 72, 6, 8, 74⟩,
  ⟨349, 73, 6, 8, 88⟩,
  ⟨349, 80, 6, 6, 82⟩,
  ⟨349, 81, 6, 8, 94⟩,
  ⟨349, 84, 6, 8, 94⟩,
  ⟨349, 85, 6, 8, 100⟩,
  ⟨349, 256, 8, 6, 50⟩,
  ⟨349, 260, 6, 8, 80⟩,
  ⟨349, 264, 6, 8, 74⟩,
  ⟨349, 272, 6, 8, 80⟩,
  ⟨349, 276, 6, 8, 92⟩,
  ⟨349, 320, 6, 6, 82⟩,
  ⟨349, 324, 6, 8, 94⟩,
  ⟨349, 328, 6, 8, 90⟩,
  ⟨349, 336, 6, 8, 96⟩,
  ⟨349, 340, 6, 8, 98⟩,
  ⟨350, 2, 8, 6, 52⟩,
  ⟨350, 4, 8, 8, 52⟩,
  ⟨350, 8, 8, 8, 52⟩,
  ⟨350, 10, 6, 8, 82⟩,
  ⟨350, 16, 8, 6, 52⟩,
  ⟨350, 18, 8, 8, 84⟩,
  ⟨350, 20, 6, 8, 82⟩,
  ⟨350, 64, 8, 4, 50⟩,
  ⟨350, 66, 8, 6, 82⟩,
  ⟨350, 68, 6, 8, 82⟩,
  ⟨350, 72, 6, 8, 82⟩,
  ⟨350, 74, 6, 8, 96⟩,
  ⟨350, 80, 8, 6, 84⟩,
  ⟨350, 82, 8, 8, 100⟩,
  ⟨350, 84, 6, 8, 98⟩,
  ⟨350, 256, 8, 4, 50⟩,
  ⟨350, 258, 8, 6, 84⟩,
  ⟨350, 260, 6, 8, 82⟩,
  ⟨350, 264, 6, 8, 82⟩,
  ⟨350, 266, 6, 8, 98⟩,
  ⟨350, 272, 8, 6, 82⟩,
  ⟨350, 274, 8, 8, 100⟩,
  ⟨350, 276, 6, 8, 96⟩,
  ⟨350, 320, 8, 6, 80⟩,
  ⟨350, 322, 8, 6, 100⟩,
  ⟨350, 324, 6, 8, 96⟩,
  ⟨350, 328, 6, 8, 96⟩,
  ⟨350, 330, 6, 8, 102⟩,
  ⟨350, 336, 8, 6, 100⟩,
  ⟨350, 338, 8, 8, 102⟩,
  ⟨350, 340, 6, 8, 102⟩]

theorem erdos1011PriceS10A5L9Range349Keys : erdos1011PriceS10A5L9Range349Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range349Domain 349 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range349Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range349Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range349 {R J : Nat}
    (hR : 349 ≤ R ∧ R < 351) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range349Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range349Keys erdos1011PriceS10A5L9Range349Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range349

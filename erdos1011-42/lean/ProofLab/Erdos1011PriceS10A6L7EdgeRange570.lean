import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange570Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange570Table : List Erdos1011PriceWitness := [
  ⟨570, 2, 10, 6, 48⟩,
  ⟨570, 8, 10, 8, 48⟩,
  ⟨570, 10, 8, 8, 76⟩,
  ⟨570, 16, 8, 10, 48⟩,
  ⟨570, 18, 8, 10, 74⟩,
  ⟨570, 32, 8, 8, 50⟩,
  ⟨570, 34, 8, 8, 74⟩,
  ⟨570, 40, 8, 8, 76⟩,
  ⟨570, 42, 8, 10, 86⟩,
  ⟨570, 512, 8, 10, 48⟩,
  ⟨570, 514, 8, 10, 74⟩,
  ⟨570, 520, 8, 10, 74⟩,
  ⟨570, 522, 8, 10, 86⟩,
  ⟨570, 528, 8, 10, 74⟩,
  ⟨570, 530, 8, 10, 86⟩,
  ⟨570, 544, 8, 10, 74⟩,
  ⟨570, 546, 8, 10, 84⟩,
  ⟨570, 552, 8, 10, 86⟩,
  ⟨570, 554, 8, 10, 84⟩,
  ⟨571, 1, 8, 6, 52⟩,
  ⟨571, 2, 8, 6, 52⟩,
  ⟨571, 8, 8, 6, 52⟩,
  ⟨571, 9, 8, 8, 84⟩,
  ⟨571, 10, 8, 8, 86⟩,
  ⟨571, 16, 8, 8, 52⟩,
  ⟨571, 17, 6, 8, 86⟩,
  ⟨571, 18, 6, 8, 86⟩,
  ⟨571, 32, 8, 6, 52⟩,
  ⟨571, 33, 8, 8, 86⟩,
  ⟨571, 34, 8, 8, 84⟩,
  ⟨571, 40, 8, 8, 84⟩,
  ⟨571, 41, 8, 8, 104⟩,
  ⟨571, 42, 8, 8, 104⟩,
  ⟨571, 512, 8, 8, 52⟩,
  ⟨571, 513, 6, 8, 86⟩,
  ⟨571, 514, 6, 8, 86⟩,
  ⟨571, 520, 6, 8, 86⟩,
  ⟨571, 521, 6, 10, 100⟩,
  ⟨571, 522, 6, 10, 102⟩,
  ⟨571, 528, 6, 10, 78⟩,
  ⟨571, 529, 6, 10, 94⟩,
  ⟨571, 530, 6, 10, 94⟩,
  ⟨571, 544, 6, 8, 86⟩,
  ⟨571, 545, 6, 10, 102⟩,
  ⟨571, 546, 6, 10, 100⟩,
  ⟨571, 552, 6, 10, 100⟩,
  ⟨571, 553, 6, 10, 106⟩,
  ⟨571, 554, 6, 10, 106⟩,
  ⟨572, 4, 8, 8, 46⟩,
  ⟨572, 8, 8, 8, 46⟩,
  ⟨572, 16, 8, 8, 46⟩,
  ⟨572, 20, 8, 10, 72⟩,
  ⟨572, 32, 8, 8, 46⟩,
  ⟨572, 36, 8, 8, 72⟩,
  ⟨572, 40, 8, 10, 72⟩,
  ⟨572, 512, 8, 8, 46⟩,
  ⟨572, 516, 8, 10, 72⟩,
  ⟨572, 520, 8, 10, 72⟩,
  ⟨572, 528, 8, 10, 72⟩,
  ⟨572, 532, 8, 10, 86⟩,
  ⟨572, 544, 8, 10, 72⟩,
  ⟨572, 548, 8, 10, 84⟩,
  ⟨572, 552, 8, 10, 86⟩]

theorem erdos1011PriceS10A6L7EdgeRange570Keys : erdos1011PriceS10A6L7EdgeRange570Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange570Domain 570 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange570Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange570Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange570 {R J : Nat}
    (hR : 570 ≤ R ∧ R < 573) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange570Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange570Keys erdos1011PriceS10A6L7EdgeRange570Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange570

import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange754Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange754Table : List Erdos1011PriceWitness := [
  ⟨754, 2, 8, 4, 46⟩,
  ⟨754, 16, 8, 6, 48⟩,
  ⟨754, 18, 6, 6, 74⟩,
  ⟨754, 32, 6, 8, 48⟩,
  ⟨754, 34, 6, 8, 74⟩,
  ⟨754, 64, 8, 6, 46⟩,
  ⟨754, 66, 6, 6, 76⟩,
  ⟨754, 80, 6, 6, 76⟩,
  ⟨754, 82, 6, 8, 90⟩,
  ⟨754, 128, 6, 8, 48⟩,
  ⟨754, 130, 6, 8, 74⟩,
  ⟨754, 144, 6, 8, 74⟩,
  ⟨754, 146, 6, 8, 88⟩,
  ⟨754, 160, 6, 8, 74⟩,
  ⟨754, 162, 6, 8, 90⟩,
  ⟨754, 192, 6, 8, 74⟩,
  ⟨754, 194, 6, 8, 90⟩,
  ⟨754, 208, 6, 8, 90⟩,
  ⟨754, 210, 6, 8, 96⟩,
  ⟨754, 512, 6, 8, 48⟩,
  ⟨754, 514, 6, 8, 74⟩,
  ⟨754, 528, 6, 8, 74⟩,
  ⟨754, 530, 6, 8, 88⟩,
  ⟨754, 544, 6, 8, 74⟩,
  ⟨754, 546, 6, 8, 90⟩,
  ⟨754, 576, 6, 8, 74⟩,
  ⟨754, 578, 6, 8, 90⟩,
  ⟨754, 592, 6, 8, 90⟩,
  ⟨754, 594, 6, 8, 96⟩,
  ⟨754, 640, 6, 8, 74⟩,
  ⟨754, 642, 6, 8, 90⟩,
  ⟨754, 656, 6, 10, 90⟩,
  ⟨754, 658, 6, 10, 94⟩,
  ⟨754, 672, 4, 10, 86⟩,
  ⟨754, 674, 4, 10, 92⟩,
  ⟨754, 704, 6, 10, 90⟩,
  ⟨754, 706, 6, 10, 96⟩,
  ⟨754, 720, 4, 10, 96⟩,
  ⟨754, 722, 6, 10, 92⟩]

theorem erdos1011PriceS10A6L7EdgeRange754Keys : erdos1011PriceS10A6L7EdgeRange754Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange754Domain 754 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange754Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange754Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange754 {R J : Nat}
    (hR : 754 ≤ R ∧ R < 755) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange754Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange754Keys erdos1011PriceS10A6L7EdgeRange754Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange754

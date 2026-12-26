import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange756Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange756Table : List Erdos1011PriceWitness := [
  ⟨756, 4, 8, 4, 46⟩,
  ⟨756, 16, 8, 6, 46⟩,
  ⟨756, 20, 6, 6, 76⟩,
  ⟨756, 32, 6, 8, 48⟩,
  ⟨756, 36, 6, 8, 74⟩,
  ⟨756, 64, 8, 6, 48⟩,
  ⟨756, 68, 6, 6, 74⟩,
  ⟨756, 80, 6, 6, 76⟩,
  ⟨756, 84, 6, 8, 90⟩,
  ⟨756, 128, 6, 8, 48⟩,
  ⟨756, 132, 6, 8, 74⟩,
  ⟨756, 144, 6, 8, 74⟩,
  ⟨756, 148, 6, 8, 90⟩,
  ⟨756, 160, 6, 8, 74⟩,
  ⟨756, 164, 6, 8, 90⟩,
  ⟨756, 192, 6, 8, 74⟩,
  ⟨756, 196, 6, 8, 88⟩,
  ⟨756, 208, 6, 8, 90⟩,
  ⟨756, 212, 6, 8, 96⟩,
  ⟨756, 512, 6, 8, 48⟩,
  ⟨756, 516, 6, 8, 74⟩,
  ⟨756, 528, 6, 8, 74⟩,
  ⟨756, 532, 6, 8, 90⟩,
  ⟨756, 544, 6, 8, 74⟩,
  ⟨756, 548, 6, 8, 90⟩,
  ⟨756, 576, 6, 8, 74⟩,
  ⟨756, 580, 6, 8, 88⟩,
  ⟨756, 592, 6, 8, 90⟩,
  ⟨756, 596, 6, 8, 96⟩,
  ⟨756, 640, 6, 8, 74⟩,
  ⟨756, 644, 6, 8, 90⟩,
  ⟨756, 656, 6, 10, 90⟩,
  ⟨756, 660, 6, 10, 96⟩,
  ⟨756, 672, 4, 10, 86⟩,
  ⟨756, 676, 4, 10, 92⟩,
  ⟨756, 704, 6, 10, 90⟩,
  ⟨756, 708, 6, 10, 94⟩,
  ⟨756, 720, 4, 10, 96⟩,
  ⟨756, 724, 6, 10, 92⟩]

theorem erdos1011PriceS10A6L7EdgeRange756Keys : erdos1011PriceS10A6L7EdgeRange756Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange756Domain 756 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange756Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange756Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange756 {R J : Nat}
    (hR : 756 ≤ R ∧ R < 757) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange756Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange756Keys erdos1011PriceS10A6L7EdgeRange756Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange756

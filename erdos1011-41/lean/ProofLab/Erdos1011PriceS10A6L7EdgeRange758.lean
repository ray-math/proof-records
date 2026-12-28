import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange758Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange758Table : List Erdos1011PriceWitness := [
  ⟨758, 2, 6, 4, 48⟩,
  ⟨758, 4, 6, 4, 48⟩,
  ⟨758, 16, 6, 4, 48⟩,
  ⟨758, 18, 6, 6, 78⟩,
  ⟨758, 20, 6, 6, 80⟩,
  ⟨758, 32, 6, 6, 48⟩,
  ⟨758, 34, 6, 6, 80⟩,
  ⟨758, 36, 6, 6, 80⟩,
  ⟨758, 64, 6, 4, 48⟩,
  ⟨758, 66, 6, 6, 80⟩,
  ⟨758, 68, 6, 6, 78⟩,
  ⟨758, 80, 6, 6, 78⟩,
  ⟨758, 82, 6, 6, 100⟩,
  ⟨758, 84, 6, 6, 100⟩,
  ⟨758, 128, 6, 6, 48⟩,
  ⟨758, 130, 6, 6, 80⟩,
  ⟨758, 132, 6, 6, 80⟩,
  ⟨758, 144, 6, 6, 80⟩,
  ⟨758, 146, 4, 8, 98⟩,
  ⟨758, 148, 4, 8, 100⟩,
  ⟨758, 160, 4, 8, 76⟩,
  ⟨758, 162, 4, 8, 92⟩,
  ⟨758, 164, 4, 8, 92⟩,
  ⟨758, 192, 6, 6, 80⟩,
  ⟨758, 194, 4, 8, 100⟩,
  ⟨758, 196, 4, 8, 98⟩,
  ⟨758, 208, 4, 8, 98⟩,
  ⟨758, 210, 4, 8, 108⟩,
  ⟨758, 212, 4, 8, 108⟩,
  ⟨758, 512, 6, 6, 48⟩,
  ⟨758, 514, 6, 6, 80⟩,
  ⟨758, 516, 6, 6, 80⟩,
  ⟨758, 528, 6, 6, 80⟩,
  ⟨758, 530, 4, 8, 98⟩,
  ⟨758, 532, 4, 8, 100⟩,
  ⟨758, 544, 4, 8, 76⟩,
  ⟨758, 546, 4, 8, 92⟩,
  ⟨758, 548, 4, 8, 92⟩,
  ⟨758, 576, 6, 6, 80⟩,
  ⟨758, 578, 4, 8, 100⟩,
  ⟨758, 580, 4, 8, 98⟩,
  ⟨758, 592, 4, 8, 98⟩,
  ⟨758, 594, 4, 8, 108⟩,
  ⟨758, 596, 4, 8, 108⟩,
  ⟨758, 640, 4, 8, 76⟩,
  ⟨758, 642, 4, 8, 92⟩,
  ⟨758, 644, 4, 8, 92⟩,
  ⟨758, 656, 4, 8, 92⟩,
  ⟨758, 658, 4, 8, 102⟩,
  ⟨758, 660, 4, 10, 104⟩,
  ⟨758, 672, 4, 10, 88⟩,
  ⟨758, 674, 3, 10, 97⟩,
  ⟨758, 676, 3, 10, 97⟩,
  ⟨758, 704, 4, 8, 92⟩,
  ⟨758, 706, 4, 10, 104⟩,
  ⟨758, 708, 4, 8, 102⟩,
  ⟨758, 720, 4, 8, 102⟩,
  ⟨758, 722, 4, 10, 106⟩,
  ⟨758, 724, 4, 10, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange758Keys : erdos1011PriceS10A6L7EdgeRange758Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange758Domain 758 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange758Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange758Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange758 {R J : Nat}
    (hR : 758 ≤ R ∧ R < 759) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange758Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange758Keys erdos1011PriceS10A6L7EdgeRange758Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange758

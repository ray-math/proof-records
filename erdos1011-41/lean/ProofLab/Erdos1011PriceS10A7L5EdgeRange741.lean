import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange741Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange741Table : List Erdos1011PriceWitness := [
  ⟨741, 1, 8, 4, 46⟩,
  ⟨741, 4, 8, 4, 46⟩,
  ⟨741, 5, 6, 6, 76⟩,
  ⟨741, 32, 8, 8, 48⟩,
  ⟨741, 33, 6, 8, 76⟩,
  ⟨741, 36, 6, 8, 76⟩,
  ⟨741, 37, 6, 8, 90⟩,
  ⟨741, 64, 8, 8, 48⟩,
  ⟨741, 65, 6, 8, 76⟩,
  ⟨741, 68, 6, 8, 76⟩,
  ⟨741, 69, 6, 8, 90⟩,
  ⟨741, 96, 6, 8, 76⟩,
  ⟨741, 97, 6, 8, 92⟩,
  ⟨741, 100, 6, 8, 92⟩,
  ⟨741, 101, 6, 10, 96⟩,
  ⟨741, 128, 8, 8, 48⟩,
  ⟨741, 129, 6, 8, 76⟩,
  ⟨741, 132, 6, 8, 76⟩,
  ⟨741, 133, 6, 8, 90⟩,
  ⟨741, 160, 6, 8, 76⟩,
  ⟨741, 161, 6, 8, 92⟩,
  ⟨741, 164, 6, 8, 92⟩,
  ⟨741, 165, 6, 10, 96⟩,
  ⟨741, 192, 6, 8, 76⟩,
  ⟨741, 193, 6, 8, 92⟩,
  ⟨741, 196, 6, 8, 92⟩,
  ⟨741, 197, 6, 10, 96⟩,
  ⟨741, 224, 4, 10, 92⟩,
  ⟨741, 225, 4, 10, 98⟩,
  ⟨741, 228, 4, 10, 98⟩,
  ⟨741, 229, 6, 10, 94⟩,
  ⟨741, 512, 8, 8, 48⟩,
  ⟨741, 513, 6, 8, 76⟩,
  ⟨741, 516, 6, 8, 76⟩,
  ⟨741, 517, 6, 8, 90⟩,
  ⟨741, 544, 6, 8, 76⟩,
  ⟨741, 545, 6, 8, 92⟩,
  ⟨741, 548, 6, 8, 92⟩,
  ⟨741, 549, 6, 10, 96⟩,
  ⟨741, 576, 6, 8, 76⟩,
  ⟨741, 577, 6, 8, 92⟩,
  ⟨741, 580, 6, 8, 92⟩,
  ⟨741, 581, 6, 10, 96⟩,
  ⟨741, 608, 4, 10, 92⟩,
  ⟨741, 609, 4, 10, 98⟩,
  ⟨741, 612, 4, 10, 98⟩,
  ⟨741, 613, 6, 10, 94⟩,
  ⟨741, 640, 6, 8, 76⟩,
  ⟨741, 641, 6, 8, 92⟩,
  ⟨741, 644, 6, 8, 92⟩,
  ⟨741, 645, 6, 10, 96⟩,
  ⟨741, 672, 4, 10, 92⟩,
  ⟨741, 673, 4, 10, 98⟩,
  ⟨741, 676, 4, 10, 98⟩,
  ⟨741, 677, 6, 10, 94⟩,
  ⟨741, 704, 4, 10, 92⟩,
  ⟨741, 705, 4, 10, 98⟩,
  ⟨741, 708, 4, 10, 98⟩,
  ⟨741, 709, 6, 10, 94⟩,
  ⟨741, 736, 2, 12, 86⟩,
  ⟨741, 737, 2, 12, 84⟩,
  ⟨741, 740, 2, 12, 84⟩,
  ⟨741, 741, 0, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange741Keys : erdos1011PriceS10A7L5EdgeRange741Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange741Domain 741 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange741Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange741Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange741 {R J : Nat}
    (hR : 741 ≤ R ∧ R < 742) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange741Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange741Keys erdos1011PriceS10A7L5EdgeRange741Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange741

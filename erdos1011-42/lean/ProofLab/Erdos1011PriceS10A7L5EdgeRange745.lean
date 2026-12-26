import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange745Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange745Table : List Erdos1011PriceWitness := [
  ⟨745, 1, 8, 4, 46⟩,
  ⟨745, 8, 8, 4, 46⟩,
  ⟨745, 9, 6, 6, 76⟩,
  ⟨745, 32, 8, 8, 48⟩,
  ⟨745, 33, 6, 8, 76⟩,
  ⟨745, 40, 6, 8, 76⟩,
  ⟨745, 41, 6, 8, 90⟩,
  ⟨745, 64, 8, 8, 48⟩,
  ⟨745, 65, 6, 8, 76⟩,
  ⟨745, 72, 6, 8, 76⟩,
  ⟨745, 73, 6, 8, 90⟩,
  ⟨745, 96, 6, 8, 76⟩,
  ⟨745, 97, 6, 8, 92⟩,
  ⟨745, 104, 6, 8, 92⟩,
  ⟨745, 105, 6, 10, 96⟩,
  ⟨745, 128, 8, 8, 48⟩,
  ⟨745, 129, 6, 8, 76⟩,
  ⟨745, 136, 6, 8, 76⟩,
  ⟨745, 137, 6, 8, 90⟩,
  ⟨745, 160, 6, 8, 76⟩,
  ⟨745, 161, 6, 8, 92⟩,
  ⟨745, 168, 6, 8, 92⟩,
  ⟨745, 169, 6, 10, 96⟩,
  ⟨745, 192, 6, 8, 76⟩,
  ⟨745, 193, 6, 8, 92⟩,
  ⟨745, 200, 6, 8, 92⟩,
  ⟨745, 201, 6, 10, 96⟩,
  ⟨745, 224, 4, 10, 92⟩,
  ⟨745, 225, 4, 10, 98⟩,
  ⟨745, 232, 4, 10, 98⟩,
  ⟨745, 233, 6, 10, 94⟩,
  ⟨745, 512, 8, 8, 48⟩,
  ⟨745, 513, 6, 8, 76⟩,
  ⟨745, 520, 6, 8, 76⟩,
  ⟨745, 521, 6, 8, 90⟩,
  ⟨745, 544, 6, 8, 76⟩,
  ⟨745, 545, 6, 8, 92⟩,
  ⟨745, 552, 6, 8, 92⟩,
  ⟨745, 553, 6, 10, 96⟩,
  ⟨745, 576, 6, 8, 76⟩,
  ⟨745, 577, 6, 8, 92⟩,
  ⟨745, 584, 6, 8, 92⟩,
  ⟨745, 585, 6, 10, 96⟩,
  ⟨745, 608, 4, 10, 92⟩,
  ⟨745, 609, 4, 10, 98⟩,
  ⟨745, 616, 4, 10, 98⟩,
  ⟨745, 617, 6, 10, 94⟩,
  ⟨745, 640, 6, 8, 76⟩,
  ⟨745, 641, 6, 8, 92⟩,
  ⟨745, 648, 6, 8, 92⟩,
  ⟨745, 649, 6, 10, 96⟩,
  ⟨745, 672, 4, 10, 92⟩,
  ⟨745, 673, 4, 10, 98⟩,
  ⟨745, 680, 4, 10, 98⟩,
  ⟨745, 681, 6, 10, 94⟩,
  ⟨745, 704, 4, 10, 92⟩,
  ⟨745, 705, 4, 10, 98⟩,
  ⟨745, 712, 4, 10, 98⟩,
  ⟨745, 713, 6, 10, 94⟩,
  ⟨745, 736, 2, 12, 86⟩,
  ⟨745, 737, 2, 12, 84⟩,
  ⟨745, 744, 2, 12, 84⟩,
  ⟨745, 745, 0, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange745Keys : erdos1011PriceS10A7L5EdgeRange745Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange745Domain 745 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange745Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange745Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange745 {R J : Nat}
    (hR : 745 ≤ R ∧ R < 746) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange745Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange745Keys erdos1011PriceS10A7L5EdgeRange745Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange745

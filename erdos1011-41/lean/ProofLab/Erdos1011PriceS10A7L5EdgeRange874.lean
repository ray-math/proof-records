import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange874Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange874Table : List Erdos1011PriceWitness := [
  ⟨874, 2, 8, 4, 46⟩,
  ⟨874, 8, 8, 4, 46⟩,
  ⟨874, 10, 6, 6, 76⟩,
  ⟨874, 32, 8, 8, 48⟩,
  ⟨874, 34, 6, 8, 76⟩,
  ⟨874, 40, 6, 8, 76⟩,
  ⟨874, 42, 6, 8, 90⟩,
  ⟨874, 64, 8, 8, 48⟩,
  ⟨874, 66, 6, 8, 76⟩,
  ⟨874, 72, 6, 8, 76⟩,
  ⟨874, 74, 6, 8, 90⟩,
  ⟨874, 96, 6, 8, 76⟩,
  ⟨874, 98, 6, 8, 92⟩,
  ⟨874, 104, 6, 8, 92⟩,
  ⟨874, 106, 6, 10, 96⟩,
  ⟨874, 256, 8, 8, 48⟩,
  ⟨874, 258, 6, 8, 76⟩,
  ⟨874, 264, 6, 8, 76⟩,
  ⟨874, 266, 6, 8, 90⟩,
  ⟨874, 288, 6, 8, 76⟩,
  ⟨874, 290, 6, 8, 92⟩,
  ⟨874, 296, 6, 8, 92⟩,
  ⟨874, 298, 6, 10, 96⟩,
  ⟨874, 320, 6, 8, 76⟩,
  ⟨874, 322, 6, 8, 92⟩,
  ⟨874, 328, 6, 8, 92⟩,
  ⟨874, 330, 6, 10, 96⟩,
  ⟨874, 352, 4, 10, 92⟩,
  ⟨874, 354, 4, 10, 98⟩,
  ⟨874, 360, 4, 10, 98⟩,
  ⟨874, 362, 6, 10, 94⟩,
  ⟨874, 512, 8, 8, 48⟩,
  ⟨874, 514, 6, 8, 76⟩,
  ⟨874, 520, 6, 8, 76⟩,
  ⟨874, 522, 6, 8, 90⟩,
  ⟨874, 544, 6, 8, 76⟩,
  ⟨874, 546, 6, 8, 92⟩,
  ⟨874, 552, 6, 8, 92⟩,
  ⟨874, 554, 6, 10, 96⟩,
  ⟨874, 576, 6, 8, 76⟩,
  ⟨874, 578, 6, 8, 92⟩,
  ⟨874, 584, 6, 8, 92⟩,
  ⟨874, 586, 6, 10, 96⟩,
  ⟨874, 608, 4, 10, 92⟩,
  ⟨874, 610, 4, 10, 98⟩,
  ⟨874, 616, 4, 10, 98⟩,
  ⟨874, 618, 6, 10, 94⟩,
  ⟨874, 768, 6, 8, 76⟩,
  ⟨874, 770, 6, 8, 92⟩,
  ⟨874, 776, 6, 8, 92⟩,
  ⟨874, 778, 6, 10, 96⟩,
  ⟨874, 800, 4, 10, 92⟩,
  ⟨874, 802, 4, 10, 98⟩,
  ⟨874, 808, 4, 10, 98⟩,
  ⟨874, 810, 6, 10, 94⟩,
  ⟨874, 832, 4, 10, 92⟩,
  ⟨874, 834, 4, 10, 98⟩,
  ⟨874, 840, 4, 10, 98⟩,
  ⟨874, 842, 6, 10, 94⟩,
  ⟨874, 864, 2, 12, 86⟩,
  ⟨874, 866, 2, 12, 84⟩,
  ⟨874, 872, 2, 12, 84⟩,
  ⟨874, 874, 0, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange874Keys : erdos1011PriceS10A7L5EdgeRange874Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange874Domain 874 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange874Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange874Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange874 {R J : Nat}
    (hR : 874 ≤ R ∧ R < 875) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange874Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange874Keys erdos1011PriceS10A7L5EdgeRange874Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange874

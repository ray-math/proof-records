import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange874Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange874Table : List Erdos1011PriceWitness := [
  ⟨874, 2, 8, 4, 50⟩,
  ⟨874, 8, 8, 4, 50⟩,
  ⟨874, 10, 8, 6, 80⟩,
  ⟨874, 32, 8, 6, 52⟩,
  ⟨874, 34, 8, 6, 82⟩,
  ⟨874, 40, 8, 6, 84⟩,
  ⟨874, 42, 8, 6, 100⟩,
  ⟨874, 64, 8, 6, 52⟩,
  ⟨874, 66, 8, 6, 84⟩,
  ⟨874, 72, 8, 6, 82⟩,
  ⟨874, 74, 8, 6, 100⟩,
  ⟨874, 256, 8, 8, 52⟩,
  ⟨874, 258, 6, 8, 82⟩,
  ⟨874, 264, 6, 8, 82⟩,
  ⟨874, 266, 6, 8, 96⟩,
  ⟨874, 288, 6, 8, 82⟩,
  ⟨874, 290, 6, 8, 96⟩,
  ⟨874, 296, 6, 8, 98⟩,
  ⟨874, 298, 6, 8, 102⟩,
  ⟨874, 320, 6, 8, 82⟩,
  ⟨874, 322, 6, 8, 98⟩,
  ⟨874, 328, 6, 8, 96⟩,
  ⟨874, 330, 6, 8, 102⟩,
  ⟨874, 512, 8, 8, 52⟩,
  ⟨874, 514, 6, 8, 82⟩,
  ⟨874, 520, 6, 8, 82⟩,
  ⟨874, 522, 6, 8, 96⟩,
  ⟨874, 544, 6, 8, 82⟩,
  ⟨874, 546, 6, 8, 96⟩,
  ⟨874, 552, 6, 8, 98⟩,
  ⟨874, 554, 6, 8, 102⟩,
  ⟨874, 576, 6, 8, 82⟩,
  ⟨874, 578, 6, 8, 98⟩,
  ⟨874, 584, 6, 8, 96⟩,
  ⟨874, 586, 6, 8, 102⟩,
  ⟨874, 768, 6, 10, 74⟩,
  ⟨874, 770, 4, 10, 90⟩,
  ⟨874, 776, 4, 10, 90⟩,
  ⟨874, 778, 4, 10, 94⟩,
  ⟨874, 800, 4, 10, 84⟩,
  ⟨874, 802, 4, 10, 88⟩,
  ⟨874, 808, 4, 10, 90⟩,
  ⟨874, 810, 4, 10, 88⟩,
  ⟨874, 832, 4, 10, 84⟩,
  ⟨874, 834, 4, 10, 90⟩,
  ⟨874, 840, 4, 10, 88⟩,
  ⟨874, 842, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange874Keys : erdos1011PriceS10A6L7EdgeRange874Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange874Domain 874 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange874Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange874Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange874 {R J : Nat}
    (hR : 874 ≤ R ∧ R < 875) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange874Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange874Keys erdos1011PriceS10A6L7EdgeRange874Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange874

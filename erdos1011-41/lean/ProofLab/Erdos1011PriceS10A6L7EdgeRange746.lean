import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange746Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange746Table : List Erdos1011PriceWitness := [
  ⟨746, 2, 8, 4, 50⟩,
  ⟨746, 8, 8, 4, 50⟩,
  ⟨746, 10, 8, 6, 80⟩,
  ⟨746, 32, 8, 6, 52⟩,
  ⟨746, 34, 8, 6, 82⟩,
  ⟨746, 40, 8, 6, 84⟩,
  ⟨746, 42, 8, 6, 100⟩,
  ⟨746, 64, 8, 6, 52⟩,
  ⟨746, 66, 8, 6, 84⟩,
  ⟨746, 72, 8, 6, 82⟩,
  ⟨746, 74, 8, 6, 100⟩,
  ⟨746, 128, 8, 8, 52⟩,
  ⟨746, 130, 6, 8, 82⟩,
  ⟨746, 136, 6, 8, 82⟩,
  ⟨746, 138, 6, 8, 96⟩,
  ⟨746, 160, 6, 8, 82⟩,
  ⟨746, 162, 6, 8, 96⟩,
  ⟨746, 168, 6, 8, 98⟩,
  ⟨746, 170, 6, 8, 102⟩,
  ⟨746, 192, 6, 8, 82⟩,
  ⟨746, 194, 6, 8, 98⟩,
  ⟨746, 200, 6, 8, 96⟩,
  ⟨746, 202, 6, 8, 102⟩,
  ⟨746, 512, 8, 8, 52⟩,
  ⟨746, 514, 6, 8, 82⟩,
  ⟨746, 520, 6, 8, 82⟩,
  ⟨746, 522, 6, 8, 96⟩,
  ⟨746, 544, 6, 8, 82⟩,
  ⟨746, 546, 6, 8, 96⟩,
  ⟨746, 552, 6, 8, 98⟩,
  ⟨746, 554, 6, 8, 102⟩,
  ⟨746, 576, 6, 8, 82⟩,
  ⟨746, 578, 6, 8, 98⟩,
  ⟨746, 584, 6, 8, 96⟩,
  ⟨746, 586, 6, 8, 102⟩,
  ⟨746, 640, 6, 10, 74⟩,
  ⟨746, 642, 4, 10, 90⟩,
  ⟨746, 648, 4, 10, 90⟩,
  ⟨746, 650, 4, 10, 94⟩,
  ⟨746, 672, 4, 10, 84⟩,
  ⟨746, 674, 4, 10, 88⟩,
  ⟨746, 680, 4, 10, 90⟩,
  ⟨746, 682, 4, 10, 88⟩,
  ⟨746, 704, 4, 10, 84⟩,
  ⟨746, 706, 4, 10, 90⟩,
  ⟨746, 712, 4, 10, 88⟩,
  ⟨746, 714, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange746Keys : erdos1011PriceS10A6L7EdgeRange746Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange746Domain 746 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange746Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange746Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange746 {R J : Nat}
    (hR : 746 ≤ R ∧ R < 747) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange746Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange746Keys erdos1011PriceS10A6L7EdgeRange746Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange746

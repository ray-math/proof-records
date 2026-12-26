import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange854Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange854Table : List Erdos1011PriceWitness := [
  ⟨854, 2, 8, 6, 52⟩,
  ⟨854, 4, 8, 6, 52⟩,
  ⟨854, 16, 8, 4, 50⟩,
  ⟨854, 18, 8, 6, 82⟩,
  ⟨854, 20, 8, 6, 84⟩,
  ⟨854, 64, 8, 4, 50⟩,
  ⟨854, 66, 8, 6, 84⟩,
  ⟨854, 68, 8, 6, 82⟩,
  ⟨854, 80, 8, 6, 80⟩,
  ⟨854, 82, 8, 6, 100⟩,
  ⟨854, 84, 8, 6, 100⟩,
  ⟨854, 256, 8, 8, 52⟩,
  ⟨854, 258, 6, 8, 82⟩,
  ⟨854, 260, 6, 8, 82⟩,
  ⟨854, 272, 6, 8, 82⟩,
  ⟨854, 274, 6, 8, 96⟩,
  ⟨854, 276, 6, 8, 98⟩,
  ⟨854, 320, 6, 8, 82⟩,
  ⟨854, 322, 6, 8, 98⟩,
  ⟨854, 324, 6, 8, 96⟩,
  ⟨854, 336, 6, 8, 96⟩,
  ⟨854, 338, 6, 8, 102⟩,
  ⟨854, 340, 6, 8, 102⟩,
  ⟨854, 512, 8, 8, 52⟩,
  ⟨854, 514, 6, 8, 82⟩,
  ⟨854, 516, 6, 8, 82⟩,
  ⟨854, 528, 6, 8, 82⟩,
  ⟨854, 530, 6, 8, 96⟩,
  ⟨854, 532, 6, 8, 98⟩,
  ⟨854, 576, 6, 8, 82⟩,
  ⟨854, 578, 6, 8, 98⟩,
  ⟨854, 580, 6, 8, 96⟩,
  ⟨854, 592, 6, 8, 96⟩,
  ⟨854, 594, 6, 8, 102⟩,
  ⟨854, 596, 6, 8, 102⟩,
  ⟨854, 768, 6, 10, 74⟩,
  ⟨854, 770, 4, 10, 84⟩,
  ⟨854, 772, 4, 10, 84⟩,
  ⟨854, 784, 4, 10, 90⟩,
  ⟨854, 786, 4, 10, 88⟩,
  ⟨854, 788, 4, 10, 90⟩,
  ⟨854, 832, 4, 10, 90⟩,
  ⟨854, 834, 4, 10, 90⟩,
  ⟨854, 836, 4, 10, 88⟩,
  ⟨854, 848, 4, 10, 94⟩,
  ⟨854, 850, 4, 10, 88⟩,
  ⟨854, 852, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange854Keys : erdos1011PriceS10A6L7EdgeRange854Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange854Domain 854 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange854Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange854Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange854 {R J : Nat}
    (hR : 854 ≤ R ∧ R < 855) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange854Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange854Keys erdos1011PriceS10A6L7EdgeRange854Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange854

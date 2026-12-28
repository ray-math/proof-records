import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange853Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange853Table : List Erdos1011PriceWitness := [
  ⟨853, 1, 8, 6, 52⟩,
  ⟨853, 4, 8, 4, 50⟩,
  ⟨853, 5, 8, 6, 84⟩,
  ⟨853, 16, 8, 4, 50⟩,
  ⟨853, 17, 8, 6, 82⟩,
  ⟨853, 20, 8, 6, 80⟩,
  ⟨853, 21, 8, 6, 100⟩,
  ⟨853, 64, 8, 6, 52⟩,
  ⟨853, 68, 8, 6, 82⟩,
  ⟨853, 80, 8, 6, 84⟩,
  ⟨853, 84, 8, 6, 100⟩,
  ⟨853, 256, 8, 8, 52⟩,
  ⟨853, 257, 6, 8, 82⟩,
  ⟨853, 260, 6, 8, 82⟩,
  ⟨853, 261, 6, 8, 98⟩,
  ⟨853, 272, 6, 8, 82⟩,
  ⟨853, 273, 6, 8, 96⟩,
  ⟨853, 276, 6, 8, 96⟩,
  ⟨853, 277, 6, 8, 102⟩,
  ⟨853, 320, 6, 8, 82⟩,
  ⟨853, 324, 6, 8, 96⟩,
  ⟨853, 336, 6, 8, 98⟩,
  ⟨853, 340, 6, 8, 102⟩,
  ⟨853, 512, 8, 8, 52⟩,
  ⟨853, 513, 6, 8, 82⟩,
  ⟨853, 516, 6, 8, 82⟩,
  ⟨853, 517, 6, 8, 98⟩,
  ⟨853, 528, 6, 8, 82⟩,
  ⟨853, 529, 6, 8, 96⟩,
  ⟨853, 532, 6, 8, 96⟩,
  ⟨853, 533, 6, 8, 102⟩,
  ⟨853, 576, 6, 8, 82⟩,
  ⟨853, 580, 6, 8, 96⟩,
  ⟨853, 592, 6, 8, 98⟩,
  ⟨853, 596, 6, 8, 102⟩,
  ⟨853, 768, 6, 10, 74⟩,
  ⟨853, 769, 4, 10, 84⟩,
  ⟨853, 772, 4, 10, 90⟩,
  ⟨853, 773, 4, 10, 90⟩,
  ⟨853, 784, 4, 10, 90⟩,
  ⟨853, 785, 4, 10, 88⟩,
  ⟨853, 788, 4, 10, 94⟩,
  ⟨853, 789, 4, 10, 88⟩,
  ⟨853, 832, 4, 10, 84⟩,
  ⟨853, 836, 4, 10, 88⟩,
  ⟨853, 848, 4, 10, 90⟩,
  ⟨853, 852, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange853Keys : erdos1011PriceS10A6L7EdgeRange853Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange853Domain 853 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange853Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange853Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange853 {R J : Nat}
    (hR : 853 ≤ R ∧ R < 854) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange853Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange853Keys erdos1011PriceS10A6L7EdgeRange853Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange853

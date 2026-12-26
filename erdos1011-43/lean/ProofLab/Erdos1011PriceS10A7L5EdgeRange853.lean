import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange853Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange853Table : List Erdos1011PriceWitness := [
  ⟨853, 1, 8, 6, 54⟩,
  ⟨853, 4, 8, 4, 52⟩,
  ⟨853, 5, 8, 6, 86⟩,
  ⟨853, 16, 8, 6, 54⟩,
  ⟨853, 20, 8, 6, 86⟩,
  ⟨853, 64, 8, 8, 54⟩,
  ⟨853, 65, 8, 8, 88⟩,
  ⟨853, 68, 8, 8, 86⟩,
  ⟨853, 69, 8, 8, 106⟩,
  ⟨853, 80, 8, 8, 88⟩,
  ⟨853, 84, 8, 8, 106⟩,
  ⟨853, 256, 8, 8, 54⟩,
  ⟨853, 257, 8, 8, 88⟩,
  ⟨853, 260, 8, 8, 86⟩,
  ⟨853, 261, 8, 8, 106⟩,
  ⟨853, 272, 8, 8, 88⟩,
  ⟨853, 276, 8, 8, 106⟩,
  ⟨853, 320, 6, 10, 86⟩,
  ⟨853, 321, 6, 10, 102⟩,
  ⟨853, 324, 6, 10, 102⟩,
  ⟨853, 325, 6, 10, 108⟩,
  ⟨853, 336, 6, 10, 102⟩,
  ⟨853, 340, 6, 10, 108⟩,
  ⟨853, 512, 8, 8, 54⟩,
  ⟨853, 513, 8, 8, 88⟩,
  ⟨853, 516, 8, 8, 86⟩,
  ⟨853, 517, 8, 8, 106⟩,
  ⟨853, 528, 8, 8, 88⟩,
  ⟨853, 532, 8, 8, 106⟩,
  ⟨853, 576, 6, 10, 86⟩,
  ⟨853, 577, 6, 10, 102⟩,
  ⟨853, 580, 6, 10, 102⟩,
  ⟨853, 581, 6, 10, 108⟩,
  ⟨853, 592, 6, 10, 102⟩,
  ⟨853, 596, 6, 10, 108⟩,
  ⟨853, 768, 6, 10, 86⟩,
  ⟨853, 769, 6, 10, 102⟩,
  ⟨853, 772, 6, 10, 102⟩,
  ⟨853, 773, 6, 10, 108⟩,
  ⟨853, 784, 6, 10, 102⟩,
  ⟨853, 788, 6, 10, 108⟩,
  ⟨853, 832, 4, 12, 96⟩,
  ⟨853, 833, 4, 12, 96⟩,
  ⟨853, 836, 4, 12, 102⟩,
  ⟨853, 837, 4, 12, 96⟩,
  ⟨853, 848, 4, 12, 96⟩,
  ⟨853, 852, 4, 12, 96⟩]

theorem erdos1011PriceS10A7L5EdgeRange853Keys : erdos1011PriceS10A7L5EdgeRange853Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange853Domain 853 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange853Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange853Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange853 {R J : Nat}
    (hR : 853 ≤ R ∧ R < 854) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange853Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange853Keys erdos1011PriceS10A7L5EdgeRange853Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange853

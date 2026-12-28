import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange596Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange596Table : List Erdos1011PriceWitness := [
  ⟨596, 4, 10, 8, 44⟩,
  ⟨596, 16, 10, 8, 42⟩,
  ⟨596, 20, 10, 8, 64⟩,
  ⟨596, 64, 10, 8, 44⟩,
  ⟨596, 68, 10, 8, 64⟩,
  ⟨596, 80, 10, 8, 64⟩,
  ⟨596, 84, 10, 10, 64⟩,
  ⟨596, 512, 8, 12, 40⟩,
  ⟨596, 516, 8, 12, 58⟩,
  ⟨596, 528, 8, 10, 60⟩,
  ⟨596, 532, 8, 12, 62⟩,
  ⟨596, 576, 8, 12, 58⟩,
  ⟨596, 580, 6, 12, 58⟩,
  ⟨596, 592, 8, 12, 62⟩,
  ⟨596, 596, 0, 12, 48⟩,
  ⟨597, 1, 10, 8, 52⟩,
  ⟨597, 4, 10, 6, 50⟩,
  ⟨597, 5, 10, 8, 82⟩,
  ⟨597, 16, 10, 6, 50⟩,
  ⟨597, 17, 10, 8, 80⟩,
  ⟨597, 20, 10, 8, 78⟩,
  ⟨597, 21, 10, 8, 92⟩,
  ⟨597, 64, 10, 8, 52⟩,
  ⟨597, 68, 10, 8, 80⟩,
  ⟨597, 80, 10, 8, 82⟩,
  ⟨597, 84, 10, 8, 92⟩,
  ⟨597, 512, 8, 10, 48⟩,
  ⟨597, 513, 8, 10, 74⟩,
  ⟨597, 516, 8, 10, 74⟩,
  ⟨597, 517, 6, 10, 86⟩,
  ⟨597, 528, 8, 10, 74⟩,
  ⟨597, 529, 6, 10, 84⟩,
  ⟨597, 532, 8, 10, 84⟩,
  ⟨597, 533, 8, 10, 82⟩,
  ⟨597, 576, 8, 10, 74⟩,
  ⟨597, 580, 6, 10, 84⟩,
  ⟨597, 592, 6, 10, 86⟩,
  ⟨597, 596, 8, 10, 82⟩,
  ⟨598, 2, 10, 8, 52⟩,
  ⟨598, 4, 10, 8, 52⟩,
  ⟨598, 16, 10, 6, 50⟩,
  ⟨598, 18, 10, 8, 80⟩,
  ⟨598, 20, 10, 8, 82⟩,
  ⟨598, 64, 10, 6, 50⟩,
  ⟨598, 66, 10, 8, 82⟩,
  ⟨598, 68, 10, 8, 80⟩,
  ⟨598, 80, 10, 8, 78⟩,
  ⟨598, 82, 10, 8, 92⟩,
  ⟨598, 84, 10, 8, 92⟩,
  ⟨598, 512, 8, 10, 48⟩,
  ⟨598, 514, 8, 10, 74⟩,
  ⟨598, 516, 8, 10, 74⟩,
  ⟨598, 528, 8, 10, 74⟩,
  ⟨598, 530, 6, 10, 84⟩,
  ⟨598, 532, 6, 10, 86⟩,
  ⟨598, 576, 8, 10, 74⟩,
  ⟨598, 578, 6, 10, 86⟩,
  ⟨598, 580, 6, 10, 84⟩,
  ⟨598, 592, 8, 10, 84⟩,
  ⟨598, 594, 8, 10, 82⟩,
  ⟨598, 596, 8, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange596Keys : erdos1011PriceS10A6L7EdgeRange596Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange596Domain 596 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange596Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange596Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange596 {R J : Nat}
    (hR : 596 ≤ R ∧ R < 599) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange596Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange596Keys erdos1011PriceS10A6L7EdgeRange596Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange596

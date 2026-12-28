import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range854Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range854Table : List Erdos1011PriceWitness := [
  ⟨854, 2, 8, 6, 50⟩,
  ⟨854, 4, 8, 6, 50⟩,
  ⟨854, 16, 8, 4, 48⟩,
  ⟨854, 18, 6, 6, 76⟩,
  ⟨854, 20, 6, 6, 78⟩,
  ⟨854, 64, 8, 4, 48⟩,
  ⟨854, 66, 6, 6, 76⟩,
  ⟨854, 68, 6, 6, 76⟩,
  ⟨854, 80, 6, 6, 76⟩,
  ⟨854, 82, 6, 6, 88⟩,
  ⟨854, 84, 6, 6, 92⟩,
  ⟨854, 256, 8, 4, 48⟩,
  ⟨854, 258, 6, 6, 78⟩,
  ⟨854, 260, 6, 6, 76⟩,
  ⟨854, 272, 6, 4, 76⟩,
  ⟨854, 274, 6, 6, 90⟩,
  ⟨854, 276, 6, 6, 90⟩,
  ⟨854, 320, 6, 6, 76⟩,
  ⟨854, 322, 6, 6, 92⟩,
  ⟨854, 324, 6, 6, 88⟩,
  ⟨854, 336, 6, 6, 88⟩,
  ⟨854, 338, 6, 6, 94⟩,
  ⟨854, 340, 6, 6, 94⟩,
  ⟨854, 512, 6, 8, 44⟩,
  ⟨854, 514, 4, 8, 68⟩,
  ⟨854, 516, 4, 8, 68⟩,
  ⟨854, 528, 6, 8, 70⟩,
  ⟨854, 530, 4, 8, 78⟩,
  ⟨854, 532, 4, 8, 80⟩,
  ⟨854, 576, 6, 8, 70⟩,
  ⟨854, 578, 4, 8, 78⟩,
  ⟨854, 580, 4, 8, 78⟩,
  ⟨854, 592, 4, 8, 84⟩,
  ⟨854, 594, 4, 8, 80⟩,
  ⟨854, 596, 4, 8, 84⟩,
  ⟨854, 768, 6, 8, 70⟩,
  ⟨854, 770, 4, 8, 80⟩,
  ⟨854, 772, 4, 8, 78⟩,
  ⟨854, 784, 4, 8, 84⟩,
  ⟨854, 786, 4, 8, 82⟩,
  ⟨854, 788, 4, 8, 82⟩,
  ⟨854, 832, 4, 8, 84⟩,
  ⟨854, 834, 4, 8, 84⟩,
  ⟨854, 836, 4, 8, 80⟩,
  ⟨854, 848, 4, 8, 86⟩,
  ⟨854, 850, 4, 8, 80⟩,
  ⟨854, 852, 4, 8, 80⟩]

theorem erdos1011PriceS10A5L9Range854Keys : erdos1011PriceS10A5L9Range854Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range854Domain 854 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range854Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range854Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range854 {R J : Nat}
    (hR : 854 ≤ R ∧ R < 855) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range854Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range854Keys erdos1011PriceS10A5L9Range854Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range854

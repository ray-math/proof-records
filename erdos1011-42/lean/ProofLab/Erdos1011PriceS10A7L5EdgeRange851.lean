import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange851Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange851Table : List Erdos1011PriceWitness := [
  ⟨851, 1, 8, 8, 48⟩,
  ⟨851, 2, 8, 6, 48⟩,
  ⟨851, 16, 8, 6, 48⟩,
  ⟨851, 18, 6, 8, 80⟩,
  ⟨851, 64, 8, 8, 48⟩,
  ⟨851, 65, 6, 8, 80⟩,
  ⟨851, 66, 6, 8, 80⟩,
  ⟨851, 80, 6, 8, 80⟩,
  ⟨851, 82, 6, 8, 96⟩,
  ⟨851, 256, 8, 8, 48⟩,
  ⟨851, 257, 6, 8, 80⟩,
  ⟨851, 258, 6, 8, 80⟩,
  ⟨851, 272, 6, 8, 80⟩,
  ⟨851, 274, 6, 8, 96⟩,
  ⟨851, 320, 6, 8, 80⟩,
  ⟨851, 321, 6, 10, 96⟩,
  ⟨851, 322, 6, 10, 96⟩,
  ⟨851, 336, 6, 10, 96⟩,
  ⟨851, 338, 6, 10, 102⟩,
  ⟨851, 512, 8, 8, 48⟩,
  ⟨851, 513, 6, 8, 80⟩,
  ⟨851, 514, 6, 8, 80⟩,
  ⟨851, 528, 6, 8, 80⟩,
  ⟨851, 530, 6, 8, 96⟩,
  ⟨851, 576, 6, 8, 80⟩,
  ⟨851, 577, 6, 10, 96⟩,
  ⟨851, 578, 6, 10, 96⟩,
  ⟨851, 592, 6, 10, 96⟩,
  ⟨851, 594, 6, 10, 102⟩,
  ⟨851, 768, 6, 8, 80⟩,
  ⟨851, 769, 6, 10, 96⟩,
  ⟨851, 770, 6, 10, 96⟩,
  ⟨851, 784, 6, 10, 96⟩,
  ⟨851, 786, 6, 10, 102⟩,
  ⟨851, 832, 6, 10, 96⟩,
  ⟨851, 833, 4, 12, 104⟩,
  ⟨851, 834, 6, 12, 104⟩,
  ⟨851, 848, 6, 12, 104⟩,
  ⟨851, 850, 6, 12, 100⟩,
  ⟨852, 4, 10, 6, 48⟩,
  ⟨852, 16, 10, 6, 48⟩,
  ⟨852, 20, 8, 8, 76⟩,
  ⟨852, 64, 8, 10, 50⟩,
  ⟨852, 68, 8, 10, 76⟩,
  ⟨852, 80, 8, 10, 76⟩,
  ⟨852, 84, 8, 10, 86⟩,
  ⟨852, 256, 8, 10, 50⟩,
  ⟨852, 260, 8, 10, 76⟩,
  ⟨852, 272, 8, 10, 76⟩,
  ⟨852, 276, 8, 10, 86⟩,
  ⟨852, 320, 8, 10, 76⟩,
  ⟨852, 324, 8, 10, 88⟩,
  ⟨852, 336, 8, 10, 88⟩,
  ⟨852, 340, 8, 12, 84⟩,
  ⟨852, 512, 8, 10, 50⟩,
  ⟨852, 516, 8, 10, 76⟩,
  ⟨852, 528, 8, 10, 76⟩,
  ⟨852, 532, 8, 10, 86⟩,
  ⟨852, 576, 8, 10, 76⟩,
  ⟨852, 580, 8, 10, 88⟩,
  ⟨852, 592, 8, 10, 88⟩,
  ⟨852, 596, 8, 12, 84⟩,
  ⟨852, 768, 8, 10, 76⟩,
  ⟨852, 772, 8, 10, 88⟩,
  ⟨852, 784, 8, 10, 88⟩,
  ⟨852, 788, 8, 12, 84⟩,
  ⟨852, 832, 6, 12, 80⟩,
  ⟨852, 836, 4, 12, 80⟩,
  ⟨852, 848, 4, 12, 80⟩,
  ⟨852, 852, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange851Keys : erdos1011PriceS10A7L5EdgeRange851Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange851Domain 851 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange851Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange851Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange851 {R J : Nat}
    (hR : 851 ≤ R ∧ R < 853) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange851Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange851Keys erdos1011PriceS10A7L5EdgeRange851Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange851

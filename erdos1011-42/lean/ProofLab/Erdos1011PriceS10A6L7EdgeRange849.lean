import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange849Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange849Table : List Erdos1011PriceWitness := [
  ⟨849, 1, 8, 8, 44⟩,
  ⟨849, 16, 8, 6, 42⟩,
  ⟨849, 17, 8, 8, 68⟩,
  ⟨849, 64, 8, 6, 44⟩,
  ⟨849, 80, 8, 8, 68⟩,
  ⟨849, 256, 8, 8, 44⟩,
  ⟨849, 257, 8, 10, 70⟩,
  ⟨849, 272, 8, 8, 68⟩,
  ⟨849, 273, 8, 10, 80⟩,
  ⟨849, 320, 8, 8, 70⟩,
  ⟨849, 336, 8, 10, 80⟩,
  ⟨849, 512, 8, 8, 44⟩,
  ⟨849, 513, 8, 10, 70⟩,
  ⟨849, 528, 8, 8, 68⟩,
  ⟨849, 529, 8, 10, 80⟩,
  ⟨849, 576, 8, 8, 70⟩,
  ⟨849, 592, 8, 10, 80⟩,
  ⟨849, 768, 6, 10, 64⟩,
  ⟨849, 769, 6, 10, 74⟩,
  ⟨849, 784, 6, 10, 74⟩,
  ⟨849, 785, 6, 10, 74⟩,
  ⟨849, 832, 6, 10, 74⟩,
  ⟨849, 848, 6, 10, 76⟩,
  ⟨850, 2, 8, 6, 48⟩,
  ⟨850, 16, 8, 6, 48⟩,
  ⟨850, 18, 8, 6, 72⟩,
  ⟨850, 64, 8, 6, 46⟩,
  ⟨850, 66, 8, 6, 72⟩,
  ⟨850, 80, 8, 6, 72⟩,
  ⟨850, 82, 8, 8, 80⟩,
  ⟨850, 256, 8, 10, 46⟩,
  ⟨850, 258, 8, 10, 72⟩,
  ⟨850, 272, 8, 10, 72⟩,
  ⟨850, 274, 8, 10, 82⟩,
  ⟨850, 320, 8, 8, 72⟩,
  ⟨850, 322, 8, 10, 82⟩,
  ⟨850, 336, 8, 10, 82⟩,
  ⟨850, 338, 8, 10, 76⟩,
  ⟨850, 512, 8, 10, 46⟩,
  ⟨850, 514, 8, 10, 72⟩,
  ⟨850, 528, 8, 10, 72⟩,
  ⟨850, 530, 8, 10, 82⟩,
  ⟨850, 576, 8, 8, 72⟩,
  ⟨850, 578, 8, 10, 82⟩,
  ⟨850, 592, 8, 10, 82⟩,
  ⟨850, 594, 8, 10, 76⟩,
  ⟨850, 768, 6, 10, 64⟩,
  ⟨850, 770, 4, 10, 74⟩,
  ⟨850, 784, 4, 10, 74⟩,
  ⟨850, 786, 4, 10, 68⟩,
  ⟨850, 832, 6, 10, 74⟩,
  ⟨850, 834, 4, 10, 74⟩,
  ⟨850, 848, 4, 10, 74⟩,
  ⟨850, 850, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange849Keys : erdos1011PriceS10A6L7EdgeRange849Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange849Domain 849 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange849Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange849Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange849 {R J : Nat}
    (hR : 849 ≤ R ∧ R < 851) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange849Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange849Keys erdos1011PriceS10A6L7EdgeRange849Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange849

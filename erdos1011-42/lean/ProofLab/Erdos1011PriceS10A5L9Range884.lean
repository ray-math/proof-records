import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range884Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range884Table : List Erdos1011PriceWitness := [
  ⟨884, 4, 6, 4, 44⟩,
  ⟨884, 16, 6, 6, 44⟩,
  ⟨884, 20, 6, 6, 70⟩,
  ⟨884, 32, 6, 8, 42⟩,
  ⟨884, 36, 6, 8, 68⟩,
  ⟨884, 64, 6, 6, 44⟩,
  ⟨884, 68, 6, 6, 68⟩,
  ⟨884, 80, 6, 6, 68⟩,
  ⟨884, 84, 6, 6, 84⟩,
  ⟨884, 256, 6, 4, 44⟩,
  ⟨884, 260, 6, 4, 68⟩,
  ⟨884, 272, 6, 6, 68⟩,
  ⟨884, 276, 6, 6, 82⟩,
  ⟨884, 288, 6, 8, 68⟩,
  ⟨884, 292, 6, 8, 82⟩,
  ⟨884, 320, 6, 6, 70⟩,
  ⟨884, 324, 6, 6, 82⟩,
  ⟨884, 336, 6, 6, 84⟩,
  ⟨884, 340, 6, 8, 88⟩,
  ⟨884, 512, 6, 8, 42⟩,
  ⟨884, 516, 6, 8, 68⟩,
  ⟨884, 528, 6, 8, 68⟩,
  ⟨884, 532, 6, 8, 84⟩,
  ⟨884, 544, 4, 8, 64⟩,
  ⟨884, 548, 4, 8, 76⟩,
  ⟨884, 576, 6, 8, 68⟩,
  ⟨884, 580, 6, 8, 82⟩,
  ⟨884, 592, 4, 8, 82⟩,
  ⟨884, 596, 4, 8, 88⟩,
  ⟨884, 768, 6, 8, 68⟩,
  ⟨884, 772, 6, 8, 82⟩,
  ⟨884, 784, 6, 8, 82⟩,
  ⟨884, 788, 6, 8, 86⟩,
  ⟨884, 800, 4, 8, 76⟩,
  ⟨884, 804, 4, 8, 80⟩,
  ⟨884, 832, 6, 8, 84⟩,
  ⟨884, 836, 6, 8, 86⟩,
  ⟨884, 848, 4, 8, 88⟩,
  ⟨884, 852, 6, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range884Keys : erdos1011PriceS10A5L9Range884Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range884Domain 884 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range884Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range884Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range884 {R J : Nat}
    (hR : 884 ≤ R ∧ R < 885) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range884Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range884Keys erdos1011PriceS10A5L9Range884Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range884

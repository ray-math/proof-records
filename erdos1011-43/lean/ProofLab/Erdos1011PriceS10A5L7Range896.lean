import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range896Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range896Table : List Erdos1011PriceWitness := [
  ⟨896, 128, 8, 8, 24⟩,
  ⟨896, 256, 8, 8, 24⟩,
  ⟨896, 384, 8, 10, 36⟩,
  ⟨896, 512, 8, 8, 24⟩,
  ⟨896, 640, 8, 10, 36⟩,
  ⟨896, 768, 8, 10, 36⟩,
  ⟨896, 896, 0, 10, 30⟩,
  ⟨897, 1, 8, 6, 30⟩,
  ⟨897, 128, 8, 8, 32⟩,
  ⟨897, 129, 8, 8, 48⟩,
  ⟨897, 256, 8, 8, 32⟩,
  ⟨897, 257, 8, 8, 48⟩,
  ⟨897, 384, 6, 10, 52⟩,
  ⟨897, 385, 8, 10, 54⟩,
  ⟨897, 512, 8, 8, 32⟩,
  ⟨897, 513, 8, 8, 48⟩,
  ⟨897, 640, 6, 10, 52⟩,
  ⟨897, 641, 8, 10, 54⟩,
  ⟨897, 768, 6, 10, 52⟩,
  ⟨897, 769, 8, 10, 54⟩,
  ⟨897, 896, 4, 10, 48⟩,
  ⟨897, 897, 0, 10, 40⟩,
  ⟨898, 2, 8, 6, 30⟩,
  ⟨898, 128, 8, 8, 32⟩,
  ⟨898, 130, 8, 8, 48⟩,
  ⟨898, 256, 8, 8, 32⟩,
  ⟨898, 258, 8, 8, 48⟩,
  ⟨898, 384, 6, 10, 52⟩,
  ⟨898, 386, 8, 10, 54⟩,
  ⟨898, 512, 8, 8, 32⟩,
  ⟨898, 514, 8, 8, 48⟩,
  ⟨898, 640, 6, 10, 52⟩,
  ⟨898, 642, 8, 10, 54⟩,
  ⟨898, 768, 6, 10, 52⟩,
  ⟨898, 770, 8, 10, 54⟩,
  ⟨898, 896, 4, 10, 48⟩,
  ⟨898, 898, 0, 10, 40⟩,
  ⟨899, 1, 6, 6, 36⟩,
  ⟨899, 2, 6, 6, 36⟩,
  ⟨899, 128, 6, 6, 36⟩,
  ⟨899, 129, 6, 8, 56⟩,
  ⟨899, 130, 6, 8, 56⟩,
  ⟨899, 256, 6, 6, 36⟩,
  ⟨899, 257, 6, 8, 56⟩,
  ⟨899, 258, 6, 8, 56⟩,
  ⟨899, 384, 6, 8, 56⟩,
  ⟨899, 385, 6, 10, 68⟩,
  ⟨899, 386, 6, 10, 68⟩,
  ⟨899, 512, 6, 6, 36⟩,
  ⟨899, 513, 6, 8, 56⟩,
  ⟨899, 514, 6, 8, 56⟩,
  ⟨899, 640, 6, 8, 56⟩,
  ⟨899, 641, 6, 10, 68⟩,
  ⟨899, 642, 6, 10, 68⟩,
  ⟨899, 768, 6, 8, 56⟩,
  ⟨899, 769, 6, 10, 68⟩,
  ⟨899, 770, 6, 10, 68⟩,
  ⟨899, 896, 4, 10, 66⟩,
  ⟨899, 897, 4, 10, 62⟩,
  ⟨899, 898, 4, 10, 62⟩,
  ⟨900, 4, 8, 6, 30⟩,
  ⟨900, 128, 8, 8, 32⟩,
  ⟨900, 132, 8, 8, 48⟩,
  ⟨900, 256, 8, 8, 32⟩,
  ⟨900, 260, 8, 8, 48⟩,
  ⟨900, 384, 6, 10, 52⟩,
  ⟨900, 388, 8, 10, 54⟩,
  ⟨900, 512, 8, 8, 32⟩,
  ⟨900, 516, 8, 8, 48⟩,
  ⟨900, 640, 6, 10, 52⟩,
  ⟨900, 644, 8, 10, 54⟩,
  ⟨900, 768, 6, 10, 52⟩,
  ⟨900, 772, 8, 10, 54⟩,
  ⟨900, 896, 4, 10, 48⟩,
  ⟨900, 900, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L7Range896Keys : erdos1011PriceS10A5L7Range896Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range896Domain 896 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range896Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range896Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range896 {R J : Nat}
    (hR : 896 ≤ R ∧ R < 901) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range896Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range896Keys erdos1011PriceS10A5L7Range896Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range896

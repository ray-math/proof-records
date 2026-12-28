import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange960Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange960Table : List Erdos1011PriceWitness := [
  ⟨960, 64, 8, 8, 32⟩,
  ⟨960, 128, 8, 8, 32⟩,
  ⟨960, 192, 8, 10, 52⟩,
  ⟨960, 256, 8, 8, 32⟩,
  ⟨960, 320, 8, 10, 52⟩,
  ⟨960, 384, 8, 10, 52⟩,
  ⟨960, 448, 8, 12, 60⟩,
  ⟨960, 512, 8, 8, 32⟩,
  ⟨960, 576, 8, 10, 52⟩,
  ⟨960, 640, 8, 10, 52⟩,
  ⟨960, 704, 8, 12, 60⟩,
  ⟨960, 768, 8, 10, 52⟩,
  ⟨960, 832, 8, 12, 60⟩,
  ⟨960, 896, 8, 12, 60⟩,
  ⟨960, 960, 0, 12, 48⟩,
  ⟨961, 1, 8, 6, 38⟩,
  ⟨961, 64, 8, 8, 40⟩,
  ⟨961, 65, 8, 8, 64⟩,
  ⟨961, 128, 8, 8, 40⟩,
  ⟨961, 129, 8, 8, 64⟩,
  ⟨961, 192, 6, 10, 68⟩,
  ⟨961, 193, 6, 10, 78⟩,
  ⟨961, 256, 8, 8, 40⟩,
  ⟨961, 257, 8, 8, 64⟩,
  ⟨961, 320, 6, 10, 68⟩,
  ⟨961, 321, 6, 10, 78⟩,
  ⟨961, 384, 6, 10, 68⟩,
  ⟨961, 385, 6, 10, 78⟩,
  ⟨961, 448, 6, 10, 78⟩,
  ⟨961, 449, 6, 12, 78⟩,
  ⟨961, 512, 8, 8, 40⟩,
  ⟨961, 513, 8, 8, 64⟩,
  ⟨961, 576, 6, 10, 68⟩,
  ⟨961, 577, 6, 10, 78⟩,
  ⟨961, 640, 6, 10, 68⟩,
  ⟨961, 641, 6, 10, 78⟩,
  ⟨961, 704, 6, 10, 78⟩,
  ⟨961, 705, 6, 12, 78⟩,
  ⟨961, 768, 6, 10, 68⟩,
  ⟨961, 769, 6, 10, 78⟩,
  ⟨961, 832, 6, 10, 78⟩,
  ⟨961, 833, 6, 12, 78⟩,
  ⟨961, 896, 6, 10, 78⟩,
  ⟨961, 897, 6, 12, 78⟩,
  ⟨961, 960, 4, 12, 68⟩,
  ⟨961, 961, 0, 12, 60⟩,
  ⟨962, 2, 8, 6, 38⟩,
  ⟨962, 64, 8, 8, 40⟩,
  ⟨962, 66, 8, 8, 64⟩,
  ⟨962, 128, 8, 8, 40⟩,
  ⟨962, 130, 8, 8, 64⟩,
  ⟨962, 192, 6, 10, 68⟩,
  ⟨962, 194, 6, 10, 78⟩,
  ⟨962, 256, 8, 8, 40⟩,
  ⟨962, 258, 8, 8, 64⟩,
  ⟨962, 320, 6, 10, 68⟩,
  ⟨962, 322, 6, 10, 78⟩,
  ⟨962, 384, 6, 10, 68⟩,
  ⟨962, 386, 6, 10, 78⟩,
  ⟨962, 448, 6, 10, 78⟩,
  ⟨962, 450, 6, 12, 78⟩,
  ⟨962, 512, 8, 8, 40⟩,
  ⟨962, 514, 8, 8, 64⟩,
  ⟨962, 576, 6, 10, 68⟩,
  ⟨962, 578, 6, 10, 78⟩,
  ⟨962, 640, 6, 10, 68⟩,
  ⟨962, 642, 6, 10, 78⟩,
  ⟨962, 704, 6, 10, 78⟩,
  ⟨962, 706, 6, 12, 78⟩,
  ⟨962, 768, 6, 10, 68⟩,
  ⟨962, 770, 6, 10, 78⟩,
  ⟨962, 832, 6, 10, 78⟩,
  ⟨962, 834, 6, 12, 78⟩,
  ⟨962, 896, 6, 10, 78⟩,
  ⟨962, 898, 6, 12, 78⟩,
  ⟨962, 960, 4, 12, 68⟩,
  ⟨962, 962, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange960Keys : erdos1011PriceS10A6L5StarRange960Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange960Domain 960 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange960Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange960Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange960 {R J : Nat}
    (hR : 960 ≤ R ∧ R < 963) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange960Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange960Keys erdos1011PriceS10A6L5StarRange960Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange960

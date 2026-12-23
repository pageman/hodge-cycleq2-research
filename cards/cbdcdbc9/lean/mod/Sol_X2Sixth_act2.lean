import CycleQ2Preamble

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 200000

noncomputable section

open HodgeComputer HodgeComputer.CycleQ2 MvPolynomial
open scoped BigOperators

namespace HodgeComputer.CycleQ2

lemma contrib_hExp_1_0 : contrib hExp (S6.mk 0 0 9 6 0 13) 1 = [] := by rfl
lemma contrib_hExp_1_1 : contrib hExp (S6.mk 0 0 9 6 6 7) 1 = [] := by rfl
lemma contrib_hExp_1_2 : contrib hExp (S6.mk 0 0 9 6 12 1) 1 = [] := by rfl
lemma contrib_hExp_1_3 : contrib hExp (S6.mk 0 0 9 12 0 7) 1 = [] := by rfl
lemma contrib_hExp_1_4 : contrib hExp (S6.mk 0 0 9 12 6 1) 1 = [] := by rfl
lemma contrib_hExp_1_5 : contrib hExp (S6.mk 0 0 9 18 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_6 : contrib hExp (S6.mk 0 0 11 6 8 3) 1 = [] := by rfl
lemma contrib_hExp_1_7 : contrib hExp (S6.mk 0 0 11 12 2 3) 1 = [] := by rfl
lemma contrib_hExp_1_8 : contrib hExp (S6.mk 0 0 15 6 0 7) 1 = [(S6.mk 0 1 3 4 0 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_9 : contrib hExp (S6.mk 0 0 15 6 6 1) 1 = [] := by rfl
lemma contrib_hExp_1_10 : contrib hExp (S6.mk 0 0 17 6 2 3) 1 = [(S6.mk 0 1 5 4 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_11 : contrib hExp (S6.mk 0 0 21 6 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_12 : contrib hExp (S6.mk 0 1 12 4 1 10) 1 = [(S6.mk 0 2 0 2 1 8, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_13 : contrib hExp (S6.mk 0 1 14 4 3 6) 1 = [(S6.mk 0 2 2 2 3 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_14 : contrib hExp (S6.mk 0 1 16 4 5 2) 1 = [(S6.mk 0 2 4 2 5 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_15 : contrib hExp (S6.mk 0 1 18 4 1 4) 1 = [(S6.mk 0 2 6 2 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_16 : contrib hExp (S6.mk 0 2 11 2 4 9) 1 = [] := by rfl
lemma contrib_hExp_1_17 : contrib hExp (S6.mk 0 2 11 2 10 3) 1 = [] := by rfl
lemma contrib_hExp_1_18 : contrib hExp (S6.mk 0 2 11 8 4 3) 1 = [] := by rfl
lemma contrib_hExp_1_19 : contrib hExp (S6.mk 0 2 13 2 0 11) 1 = [(S6.mk 0 3 1 0 0 9, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_20 : contrib hExp (S6.mk 0 2 15 2 2 7) 1 = [(S6.mk 0 3 3 0 2 5, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_21 : contrib hExp (S6.mk 0 2 17 2 4 3) 1 = [(S6.mk 0 3 5 0 4 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_22 : contrib hExp (S6.mk 0 2 19 2 0 5) 1 = [(S6.mk 0 3 7 0 0 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_23 : contrib hExp (S6.mk 0 3 10 6 1 8) 1 = [] := by rfl
lemma contrib_hExp_1_24 : contrib hExp (S6.mk 0 3 10 12 1 2) 1 = [] := by rfl
lemma contrib_hExp_1_25 : contrib hExp (S6.mk 0 3 12 6 3 4) 1 = [(S6.mk 0 4 0 4 3 2, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_26 : contrib hExp (S6.mk 0 3 16 6 1 2) 1 = [(S6.mk 0 4 4 4 1 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_27 : contrib hExp (S6.mk 0 4 11 4 6 3) 1 = [] := by rfl
lemma contrib_hExp_1_28 : contrib hExp (S6.mk 0 4 13 4 2 5) 1 = [(S6.mk 0 5 1 2 2 3, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_29 : contrib hExp (S6.mk 0 4 17 4 0 3) 1 = [(S6.mk 0 5 5 2 0 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_30 : contrib hExp (S6.mk 0 5 10 2 3 8) 1 = [] := by rfl
lemma contrib_hExp_1_31 : contrib hExp (S6.mk 0 5 12 2 5 4) 1 = [(S6.mk 0 6 0 0 5 2, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_32 : contrib hExp (S6.mk 0 5 14 2 1 6) 1 = [(S6.mk 0 6 2 0 1 4, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_33 : contrib hExp (S6.mk 0 5 16 2 3 2) 1 = [(S6.mk 0 6 4 0 3 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_34 : contrib hExp (S6.mk 0 6 9 6 0 7) 1 = [] := by rfl
lemma contrib_hExp_1_35 : contrib hExp (S6.mk 0 6 9 6 6 1) 1 = [] := by rfl
lemma contrib_hExp_1_36 : contrib hExp (S6.mk 0 6 9 12 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_37 : contrib hExp (S6.mk 0 6 11 6 2 3) 1 = [] := by rfl
lemma contrib_hExp_1_38 : contrib hExp (S6.mk 0 7 10 4 5 2) 1 = [] := by rfl
lemma contrib_hExp_1_39 : contrib hExp (S6.mk 0 7 12 4 1 4) 1 = [(S6.mk 0 8 0 2 1 2, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_40 : contrib hExp (S6.mk 0 8 11 2 4 3) 1 = [] := by rfl
lemma contrib_hExp_1_41 : contrib hExp (S6.mk 0 8 13 2 0 5) 1 = [(S6.mk 0 9 1 0 0 3, 9, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_42 : contrib hExp (S6.mk 0 12 9 6 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_43 : contrib hExp (S6.mk 1 0 12 7 0 8) 1 = [(S6.mk 1 1 0 5 0 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_44 : contrib hExp (S6.mk 1 0 12 7 6 2) 1 = [(S6.mk 1 1 0 5 6 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_45 : contrib hExp (S6.mk 1 0 14 7 2 4) 1 = [(S6.mk 1 1 2 5 2 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_46 : contrib hExp (S6.mk 1 0 18 7 0 2) 1 = [(S6.mk 1 1 6 5 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_47 : contrib hExp (S6.mk 1 1 13 5 5 3) 1 = [(S6.mk 1 2 1 3 5 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_48 : contrib hExp (S6.mk 1 1 15 5 1 5) 1 = [(S6.mk 1 2 3 3 1 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_49 : contrib hExp (S6.mk 1 2 12 3 2 8) 1 = [(S6.mk 1 3 0 1 2 6, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_50 : contrib hExp (S6.mk 1 2 12 9 2 2) 1 = [(S6.mk 1 3 0 7 2 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_51 : contrib hExp (S6.mk 1 2 14 3 4 4) 1 = [(S6.mk 1 3 2 1 4 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_52 : contrib hExp (S6.mk 1 2 18 3 2 2) 1 = [(S6.mk 1 3 6 1 2 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_53 : contrib hExp (S6.mk 1 3 7 1 7 9) 1 = [] := by rfl
lemma contrib_hExp_1_54 : contrib hExp (S6.mk 1 3 7 1 13 3) 1 = [] := by rfl
lemma contrib_hExp_1_55 : contrib hExp (S6.mk 1 3 7 7 7 3) 1 = [] := by rfl
lemma contrib_hExp_1_56 : contrib hExp (S6.mk 1 3 9 1 3 11) 1 = [] := by rfl
lemma contrib_hExp_1_57 : contrib hExp (S6.mk 1 3 9 1 9 5) 1 = [] := by rfl
lemma contrib_hExp_1_58 : contrib hExp (S6.mk 1 3 9 7 3 5) 1 = [] := by rfl
lemma contrib_hExp_1_59 : contrib hExp (S6.mk 1 3 11 1 5 7) 1 = [] := by rfl
lemma contrib_hExp_1_60 : contrib hExp (S6.mk 1 3 11 1 11 1) 1 = [] := by rfl
lemma contrib_hExp_1_61 : contrib hExp (S6.mk 1 3 11 7 5 1) 1 = [] := by rfl
lemma contrib_hExp_1_62 : contrib hExp (S6.mk 1 3 13 1 1 9) 1 = [] := by rfl
lemma contrib_hExp_1_63 : contrib hExp (S6.mk 1 3 13 1 7 3) 1 = [] := by rfl
lemma contrib_hExp_1_64 : contrib hExp (S6.mk 1 3 13 7 1 3) 1 = [(S6.mk 1 4 1 5 1 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_65 : contrib hExp (S6.mk 1 3 15 1 3 5) 1 = [] := by rfl
lemma contrib_hExp_1_66 : contrib hExp (S6.mk 1 3 17 1 5 1) 1 = [] := by rfl
lemma contrib_hExp_1_67 : contrib hExp (S6.mk 1 4 8 5 6 4) 1 = [] := by rfl
lemma contrib_hExp_1_68 : contrib hExp (S6.mk 1 4 10 5 2 6) 1 = [] := by rfl
lemma contrib_hExp_1_69 : contrib hExp (S6.mk 1 4 12 5 4 2) 1 = [(S6.mk 1 5 0 3 4 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_70 : contrib hExp (S6.mk 1 5 7 3 3 9) 1 = [] := by rfl
lemma contrib_hExp_1_71 : contrib hExp (S6.mk 1 5 7 3 9 3) 1 = [] := by rfl
lemma contrib_hExp_1_72 : contrib hExp (S6.mk 1 5 7 9 3 3) 1 = [] := by rfl
lemma contrib_hExp_1_73 : contrib hExp (S6.mk 1 5 9 3 5 5) 1 = [] := by rfl
lemma contrib_hExp_1_74 : contrib hExp (S6.mk 1 5 11 3 1 7) 1 = [] := by rfl
lemma contrib_hExp_1_75 : contrib hExp (S6.mk 1 5 11 3 7 1) 1 = [] := by rfl
lemma contrib_hExp_1_76 : contrib hExp (S6.mk 1 5 11 9 1 1) 1 = [] := by rfl
lemma contrib_hExp_1_77 : contrib hExp (S6.mk 1 5 13 3 3 3) 1 = [(S6.mk 1 6 1 1 3 1, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_78 : contrib hExp (S6.mk 1 5 17 3 1 1) 1 = [] := by rfl
lemma contrib_hExp_1_79 : contrib hExp (S6.mk 1 6 6 1 6 8) 1 = [] := by rfl
lemma contrib_hExp_1_80 : contrib hExp (S6.mk 1 6 6 1 12 2) 1 = [] := by rfl
lemma contrib_hExp_1_81 : contrib hExp (S6.mk 1 6 6 7 6 2) 1 = [] := by rfl
lemma contrib_hExp_1_82 : contrib hExp (S6.mk 1 6 8 1 2 10) 1 = [] := by rfl
lemma contrib_hExp_1_83 : contrib hExp (S6.mk 1 6 8 1 8 4) 1 = [] := by rfl
lemma contrib_hExp_1_84 : contrib hExp (S6.mk 1 6 8 7 2 4) 1 = [] := by rfl
lemma contrib_hExp_1_85 : contrib hExp (S6.mk 1 6 10 1 4 6) 1 = [] := by rfl
lemma contrib_hExp_1_86 : contrib hExp (S6.mk 1 6 10 1 10 0) 1 = [] := by rfl
lemma contrib_hExp_1_87 : contrib hExp (S6.mk 1 6 10 7 4 0) 1 = [] := by rfl
lemma contrib_hExp_1_88 : contrib hExp (S6.mk 1 6 12 1 6 2) 1 = [] := by rfl
lemma contrib_hExp_1_89 : contrib hExp (S6.mk 1 6 14 1 2 4) 1 = [] := by rfl
lemma contrib_hExp_1_90 : contrib hExp (S6.mk 1 7 7 5 5 3) 1 = [] := by rfl
lemma contrib_hExp_1_91 : contrib hExp (S6.mk 1 7 9 5 1 5) 1 = [] := by rfl
lemma contrib_hExp_1_92 : contrib hExp (S6.mk 1 7 11 5 3 1) 1 = [] := by rfl
lemma contrib_hExp_1_93 : contrib hExp (S6.mk 1 8 6 3 2 8) 1 = [] := by rfl
lemma contrib_hExp_1_94 : contrib hExp (S6.mk 1 8 6 3 8 2) 1 = [] := by rfl
lemma contrib_hExp_1_95 : contrib hExp (S6.mk 1 8 6 9 2 2) 1 = [] := by rfl
lemma contrib_hExp_1_96 : contrib hExp (S6.mk 1 8 8 3 4 4) 1 = [] := by rfl
lemma contrib_hExp_1_97 : contrib hExp (S6.mk 1 8 10 3 6 0) 1 = [] := by rfl
lemma contrib_hExp_1_98 : contrib hExp (S6.mk 1 8 12 3 2 2) 1 = [(S6.mk 1 9 0 1 2 0, 9, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_99 : contrib hExp (S6.mk 1 9 7 1 1 9) 1 = [] := by rfl
lemma contrib_hExp_1_100 : contrib hExp (S6.mk 1 9 9 1 3 5) 1 = [] := by rfl
lemma contrib_hExp_1_101 : contrib hExp (S6.mk 1 9 11 1 5 1) 1 = [] := by rfl
lemma contrib_hExp_1_102 : contrib hExp (S6.mk 1 9 13 1 1 3) 1 = [] := by rfl
lemma contrib_hExp_1_103 : contrib hExp (S6.mk 1 10 6 5 4 2) 1 = [] := by rfl
lemma contrib_hExp_1_104 : contrib hExp (S6.mk 1 10 10 5 2 0) 1 = [] := by rfl
lemma contrib_hExp_1_105 : contrib hExp (S6.mk 1 11 7 3 3 3) 1 = [] := by rfl
lemma contrib_hExp_1_106 : contrib hExp (S6.mk 1 11 11 3 1 1) 1 = [] := by rfl
lemma contrib_hExp_1_107 : contrib hExp (S6.mk 1 12 8 1 2 4) 1 = [] := by rfl
lemma contrib_hExp_1_108 : contrib hExp (S6.mk 1 14 6 3 2 2) 1 = [] := by rfl
lemma contrib_hExp_1_109 : contrib hExp (S6.mk 2 0 9 2 6 9) 1 = [] := by rfl
lemma contrib_hExp_1_110 : contrib hExp (S6.mk 2 0 9 8 6 3) 1 = [] := by rfl
lemma contrib_hExp_1_111 : contrib hExp (S6.mk 2 0 11 2 2 11) 1 = [] := by rfl
lemma contrib_hExp_1_112 : contrib hExp (S6.mk 2 0 11 8 2 5) 1 = [] := by rfl
lemma contrib_hExp_1_113 : contrib hExp (S6.mk 2 0 13 2 4 7) 1 = [(S6.mk 2 1 1 0 4 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_114 : contrib hExp (S6.mk 2 0 13 2 10 1) 1 = [] := by rfl
lemma contrib_hExp_1_115 : contrib hExp (S6.mk 2 0 15 2 6 3) 1 = [(S6.mk 2 1 3 0 6 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_116 : contrib hExp (S6.mk 2 0 17 2 2 5) 1 = [(S6.mk 2 1 5 0 2 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_117 : contrib hExp (S6.mk 2 1 12 6 1 6) 1 = [(S6.mk 0 1 3 4 0 5, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 3 4 0 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 0 4 1 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_118 : contrib hExp (S6.mk 2 1 14 6 3 2) 1 = [(S6.mk 0 1 5 4 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 5 4 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 2 4 3 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_119 : contrib hExp (S6.mk 2 2 9 4 2 9) 1 = [(S6.mk 0 2 0 2 1 8, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 0 2 1 8, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_120 : contrib hExp (S6.mk 2 2 9 4 8 3) 1 = [(S6.mk 0 2 0 2 7 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 0 2 7 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_121 : contrib hExp (S6.mk 2 2 9 10 2 3) 1 = [(S6.mk 0 2 0 8 1 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 0 8 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_122 : contrib hExp (S6.mk 2 2 11 4 4 5) 1 = [(S6.mk 0 2 2 2 3 4, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 2 2 3 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_123 : contrib hExp (S6.mk 2 2 13 4 6 1) 1 = [(S6.mk 0 2 4 2 5 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 4 2 5 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_124 : contrib hExp (S6.mk 2 2 15 4 2 3) 1 = [(S6.mk 0 2 6 2 1 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 6 2 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 3 2 2 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_125 : contrib hExp (S6.mk 2 3 8 2 5 8) 1 = [] := by rfl
lemma contrib_hExp_1_126 : contrib hExp (S6.mk 2 3 8 2 11 2) 1 = [] := by rfl
lemma contrib_hExp_1_127 : contrib hExp (S6.mk 2 3 8 8 5 2) 1 = [] := by rfl
lemma contrib_hExp_1_128 : contrib hExp (S6.mk 2 3 10 2 1 10) 1 = [(S6.mk 0 3 1 0 0 9, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 1 0 0 9, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_129 : contrib hExp (S6.mk 2 3 10 2 7 4) 1 = [(S6.mk 0 3 1 0 6 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 1 0 6 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_130 : contrib hExp (S6.mk 2 3 12 2 3 6) 1 = [(S6.mk 0 3 3 0 2 5, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 3 0 2 5, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 4 0 0 3 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_131 : contrib hExp (S6.mk 2 3 14 2 5 2) 1 = [(S6.mk 0 3 5 0 4 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 5 0 4 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 4 2 0 5 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_132 : contrib hExp (S6.mk 2 3 16 2 1 4) 1 = [(S6.mk 0 3 7 0 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 7 0 0 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 4 4 0 1 2, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_133 : contrib hExp (S6.mk 2 4 7 6 2 7) 1 = [] := by rfl
lemma contrib_hExp_1_134 : contrib hExp (S6.mk 2 4 7 6 8 1) 1 = [] := by rfl
lemma contrib_hExp_1_135 : contrib hExp (S6.mk 2 4 9 6 4 3) 1 = [(S6.mk 0 4 0 4 3 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 0 4 3 2, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_136 : contrib hExp (S6.mk 2 4 13 6 2 1) 1 = [(S6.mk 0 4 4 4 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 4 4 1 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_137 : contrib hExp (S6.mk 2 5 8 4 7 2) 1 = [] := by rfl
lemma contrib_hExp_1_138 : contrib hExp (S6.mk 2 5 14 4 1 2) 1 = [(S6.mk 0 5 5 2 0 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 5 2 0 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 6 2 2 1 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_139 : contrib hExp (S6.mk 2 6 7 2 10 1) 1 = [] := by rfl
lemma contrib_hExp_1_140 : contrib hExp (S6.mk 2 6 7 8 4 1) 1 = [] := by rfl
lemma contrib_hExp_1_141 : contrib hExp (S6.mk 2 6 9 2 6 3) 1 = [(S6.mk 0 6 0 0 5 2, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 6 0 0 5 2, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_142 : contrib hExp (S6.mk 2 6 11 2 2 5) 1 = [(S6.mk 0 6 2 0 1 4, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 6 2 0 1 4, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_143 : contrib hExp (S6.mk 2 6 13 2 4 1) 1 = [(S6.mk 0 6 4 0 3 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 6 4 0 3 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_144 : contrib hExp (S6.mk 2 7 6 6 1 6) 1 = [] := by rfl
lemma contrib_hExp_1_145 : contrib hExp (S6.mk 2 7 6 6 7 0) 1 = [] := by rfl
lemma contrib_hExp_1_146 : contrib hExp (S6.mk 2 7 6 12 1 0) 1 = [] := by rfl
lemma contrib_hExp_1_147 : contrib hExp (S6.mk 2 7 8 6 3 2) 1 = [] := by rfl
lemma contrib_hExp_1_148 : contrib hExp (S6.mk 2 9 6 2 3 6) 1 = [] := by rfl
lemma contrib_hExp_1_149 : contrib hExp (S6.mk 2 9 6 2 9 0) 1 = [] := by rfl
lemma contrib_hExp_1_150 : contrib hExp (S6.mk 2 9 6 8 3 0) 1 = [] := by rfl
lemma contrib_hExp_1_151 : contrib hExp (S6.mk 2 9 8 2 5 2) 1 = [] := by rfl
lemma contrib_hExp_1_152 : contrib hExp (S6.mk 2 9 12 2 3 0) 1 = [] := by rfl
lemma contrib_hExp_1_153 : contrib hExp (S6.mk 2 10 7 6 2 1) 1 = [] := by rfl
lemma contrib_hExp_1_154 : contrib hExp (S6.mk 2 11 6 4 5 0) 1 = [] := by rfl
lemma contrib_hExp_1_155 : contrib hExp (S6.mk 2 11 8 4 1 2) 1 = [] := by rfl
lemma contrib_hExp_1_156 : contrib hExp (S6.mk 2 12 7 2 4 1) 1 = [] := by rfl
lemma contrib_hExp_1_157 : contrib hExp (S6.mk 2 15 6 2 3 0) 1 = [] := by rfl
lemma contrib_hExp_1_158 : contrib hExp (S6.mk 3 0 12 3 6 4) 1 = [(S6.mk 3 1 0 1 6 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_159 : contrib hExp (S6.mk 3 1 9 1 1 13) 1 = [] := by rfl
lemma contrib_hExp_1_160 : contrib hExp (S6.mk 3 1 9 1 7 7) 1 = [] := by rfl
lemma contrib_hExp_1_161 : contrib hExp (S6.mk 3 1 9 1 13 1) 1 = [] := by rfl
lemma contrib_hExp_1_162 : contrib hExp (S6.mk 3 1 9 7 1 7) 1 = [(S6.mk 1 1 0 5 0 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 0 5 0 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_163 : contrib hExp (S6.mk 3 1 9 7 7 1) 1 = [(S6.mk 1 1 0 5 6 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 0 5 6 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_164 : contrib hExp (S6.mk 3 1 9 13 1 1) 1 = [(S6.mk 1 1 0 11 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 0 11 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_165 : contrib hExp (S6.mk 3 1 15 1 7 1) 1 = [] := by rfl
lemma contrib_hExp_1_166 : contrib hExp (S6.mk 3 3 11 3 5 3) 1 = [(S6.mk 1 3 2 1 4 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 3 2 1 4 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_167 : contrib hExp (S6.mk 3 3 15 3 3 1) 1 = [(S6.mk 1 3 6 1 2 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 3 6 1 2 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_168 : contrib hExp (S6.mk 4 0 9 4 6 5) 1 = [] := by rfl
lemma contrib_hExp_1_169 : contrib hExp (S6.mk 4 0 11 4 2 7) 1 = [] := by rfl
lemma contrib_hExp_1_170 : contrib hExp (S6.mk 4 0 11 4 8 1) 1 = [] := by rfl
lemma contrib_hExp_1_171 : contrib hExp (S6.mk 4 0 11 10 2 1) 1 = [] := by rfl
lemma contrib_hExp_1_172 : contrib hExp (S6.mk 4 0 17 4 2 1) 1 = [] := by rfl
lemma contrib_hExp_1_173 : contrib hExp (S6.mk 4 1 6 2 7 8) 1 = [] := by rfl
lemma contrib_hExp_1_174 : contrib hExp (S6.mk 4 1 6 2 13 2) 1 = [] := by rfl
lemma contrib_hExp_1_175 : contrib hExp (S6.mk 4 1 6 8 7 2) 1 = [] := by rfl
lemma contrib_hExp_1_176 : contrib hExp (S6.mk 4 1 8 2 3 10) 1 = [] := by rfl
lemma contrib_hExp_1_177 : contrib hExp (S6.mk 4 1 8 2 9 4) 1 = [] := by rfl
lemma contrib_hExp_1_178 : contrib hExp (S6.mk 4 1 8 8 3 4) 1 = [] := by rfl
lemma contrib_hExp_1_179 : contrib hExp (S6.mk 4 1 10 2 5 6) 1 = [(S6.mk 2 1 1 0 4 5, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 1 0 4 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_180 : contrib hExp (S6.mk 4 1 10 2 11 0) 1 = [] := by rfl
lemma contrib_hExp_1_181 : contrib hExp (S6.mk 4 1 10 8 5 0) 1 = [] := by rfl
lemma contrib_hExp_1_182 : contrib hExp (S6.mk 4 1 12 2 7 2) 1 = [(S6.mk 2 1 3 0 6 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 3 0 6 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 0 0 7 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_183 : contrib hExp (S6.mk 4 1 14 2 3 4) 1 = [(S6.mk 2 1 5 0 2 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 5 0 2 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 2 0 3 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_184 : contrib hExp (S6.mk 4 1 16 2 5 0) 1 = [] := by rfl
lemma contrib_hExp_1_185 : contrib hExp (S6.mk 4 1 18 2 1 2) 1 = [(S6.mk 2 1 9 0 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 9 0 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 6 0 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_186 : contrib hExp (S6.mk 4 2 7 0 6 9) 1 = [] := by rfl
lemma contrib_hExp_1_187 : contrib hExp (S6.mk 4 2 7 0 12 3) 1 = [] := by rfl
lemma contrib_hExp_1_188 : contrib hExp (S6.mk 4 2 7 6 6 3) 1 = [(S6.mk 0 1 1 4 4 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_189 : contrib hExp (S6.mk 4 2 9 0 2 11) 1 = [] := by rfl
lemma contrib_hExp_1_190 : contrib hExp (S6.mk 4 2 9 0 8 5) 1 = [] := by rfl
lemma contrib_hExp_1_191 : contrib hExp (S6.mk 4 2 9 6 2 5) 1 = [(S6.mk 0 1 3 4 0 5, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 0 4 1 4, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 0 4 1 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_192 : contrib hExp (S6.mk 4 2 11 0 4 7) 1 = [] := by rfl
lemma contrib_hExp_1_193 : contrib hExp (S6.mk 4 2 11 0 10 1) 1 = [] := by rfl
lemma contrib_hExp_1_194 : contrib hExp (S6.mk 4 2 11 6 4 1) 1 = [(S6.mk 0 1 5 4 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 2 4 3 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 2 4 3 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_195 : contrib hExp (S6.mk 4 2 13 0 6 3) 1 = [] := by rfl
lemma contrib_hExp_1_196 : contrib hExp (S6.mk 4 2 15 0 2 5) 1 = [] := by rfl
lemma contrib_hExp_1_197 : contrib hExp (S6.mk 4 2 17 0 4 1) 1 = [] := by rfl
lemma contrib_hExp_1_198 : contrib hExp (S6.mk 4 3 6 4 3 8) 1 = [(S6.mk 0 2 0 2 1 8, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_199 : contrib hExp (S6.mk 4 3 6 4 9 2) 1 = [(S6.mk 0 2 0 2 7 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_200 : contrib hExp (S6.mk 4 3 6 10 3 2) 1 = [(S6.mk 0 2 0 8 1 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_201 : contrib hExp (S6.mk 4 3 8 4 5 4) 1 = [(S6.mk 0 2 2 2 3 4, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_202 : contrib hExp (S6.mk 4 3 10 4 7 0) 1 = [(S6.mk 0 2 4 2 5 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_203 : contrib hExp (S6.mk 4 3 12 4 3 2) 1 = [(S6.mk 0 2 6 2 1 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 3 2 2 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 3 2 2 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 4 0 2 3 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_204 : contrib hExp (S6.mk 4 4 7 2 2 9) 1 = [(S6.mk 0 3 1 0 0 9, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_205 : contrib hExp (S6.mk 4 4 7 2 8 3) 1 = [(S6.mk 0 3 1 0 6 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_206 : contrib hExp (S6.mk 4 4 7 8 2 3) 1 = [(S6.mk 0 3 1 6 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_207 : contrib hExp (S6.mk 4 4 9 2 4 5) 1 = [(S6.mk 0 3 3 0 2 5, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 4 0 0 3 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 4 0 0 3 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_208 : contrib hExp (S6.mk 4 4 11 2 6 1) 1 = [(S6.mk 0 3 5 0 4 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 4 2 0 5 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 4 2 0 5 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_209 : contrib hExp (S6.mk 4 4 13 2 2 3) 1 = [(S6.mk 0 3 7 0 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 4 4 0 1 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 4 4 0 1 2, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 5 1 0 2 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_210 : contrib hExp (S6.mk 4 5 6 0 5 8) 1 = [] := by rfl
lemma contrib_hExp_1_211 : contrib hExp (S6.mk 4 5 6 0 11 2) 1 = [] := by rfl
lemma contrib_hExp_1_212 : contrib hExp (S6.mk 4 5 6 6 5 2) 1 = [(S6.mk 0 4 0 4 3 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_213 : contrib hExp (S6.mk 4 5 8 0 1 10) 1 = [] := by rfl
lemma contrib_hExp_1_214 : contrib hExp (S6.mk 4 5 8 0 7 4) 1 = [] := by rfl
lemma contrib_hExp_1_215 : contrib hExp (S6.mk 4 5 8 6 1 4) 1 = [] := by rfl
lemma contrib_hExp_1_216 : contrib hExp (S6.mk 4 5 10 0 3 6) 1 = [] := by rfl
lemma contrib_hExp_1_217 : contrib hExp (S6.mk 4 5 10 0 9 0) 1 = [] := by rfl
lemma contrib_hExp_1_218 : contrib hExp (S6.mk 4 5 10 6 3 0) 1 = [(S6.mk 0 4 4 4 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_219 : contrib hExp (S6.mk 4 5 12 0 5 2) 1 = [] := by rfl
lemma contrib_hExp_1_220 : contrib hExp (S6.mk 4 5 14 0 1 4) 1 = [] := by rfl
lemma contrib_hExp_1_221 : contrib hExp (S6.mk 4 5 16 0 3 0) 1 = [] := by rfl
lemma contrib_hExp_1_222 : contrib hExp (S6.mk 4 6 7 4 4 3) 1 = [(S6.mk 0 5 1 2 2 3, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_223 : contrib hExp (S6.mk 4 6 9 4 0 5) 1 = [] := by rfl
lemma contrib_hExp_1_224 : contrib hExp (S6.mk 4 6 11 4 2 1) 1 = [(S6.mk 0 5 5 2 0 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 6 2 2 1 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 6 2 2 1 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_225 : contrib hExp (S6.mk 4 7 6 2 1 8) 1 = [] := by rfl
lemma contrib_hExp_1_226 : contrib hExp (S6.mk 4 7 6 2 7 2) 1 = [(S6.mk 0 6 0 0 5 2, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_227 : contrib hExp (S6.mk 4 7 6 8 1 2) 1 = [] := by rfl
lemma contrib_hExp_1_228 : contrib hExp (S6.mk 4 7 8 2 3 4) 1 = [(S6.mk 0 6 2 0 1 4, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_229 : contrib hExp (S6.mk 4 7 10 2 5 0) 1 = [(S6.mk 0 6 4 0 3 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_230 : contrib hExp (S6.mk 4 7 12 2 1 2) 1 = [(S6.mk 2 7 3 0 0 1, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 7 3 0 0 1, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 8 0 0 1 0, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_231 : contrib hExp (S6.mk 4 8 7 0 6 3) 1 = [] := by rfl
lemma contrib_hExp_1_232 : contrib hExp (S6.mk 4 8 7 6 0 3) 1 = [] := by rfl
lemma contrib_hExp_1_233 : contrib hExp (S6.mk 4 8 9 0 2 5) 1 = [] := by rfl
lemma contrib_hExp_1_234 : contrib hExp (S6.mk 4 8 11 0 4 1) 1 = [] := by rfl
lemma contrib_hExp_1_235 : contrib hExp (S6.mk 4 8 13 0 0 3) 1 = [] := by rfl
lemma contrib_hExp_1_236 : contrib hExp (S6.mk 4 9 6 4 3 2) 1 = [(S6.mk 0 8 0 2 1 2, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_237 : contrib hExp (S6.mk 4 9 10 4 1 0) 1 = [] := by rfl
lemma contrib_hExp_1_238 : contrib hExp (S6.mk 4 10 7 2 2 3) 1 = [(S6.mk 0 9 1 0 0 3, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_239 : contrib hExp (S6.mk 4 10 11 2 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_240 : contrib hExp (S6.mk 4 11 6 0 5 2) 1 = [] := by rfl
lemma contrib_hExp_1_241 : contrib hExp (S6.mk 4 11 8 0 1 4) 1 = [] := by rfl
lemma contrib_hExp_1_242 : contrib hExp (S6.mk 4 11 10 0 3 0) 1 = [] := by rfl
lemma contrib_hExp_1_243 : contrib hExp (S6.mk 4 13 6 2 1 2) 1 = [] := by rfl
lemma contrib_hExp_1_244 : contrib hExp (S6.mk 4 14 7 0 0 3) 1 = [] := by rfl
lemma contrib_hExp_1_245 : contrib hExp (S6.mk 5 0 10 5 4 4) 1 = [(S6.mk 0 1 1 4 4 3, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 1 4 4 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_246 : contrib hExp (S6.mk 5 0 12 5 0 6) 1 = [(S6.mk 0 1 3 4 0 5, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 3 4 0 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 0 3 0 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_247 : contrib hExp (S6.mk 5 0 14 5 2 2) 1 = [(S6.mk 0 1 5 4 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 5 4 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 2 3 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_248 : contrib hExp (S6.mk 5 1 7 3 5 7) 1 = [] := by rfl
lemma contrib_hExp_1_249 : contrib hExp (S6.mk 5 1 7 3 11 1) 1 = [] := by rfl
lemma contrib_hExp_1_250 : contrib hExp (S6.mk 5 1 7 9 5 1) 1 = [] := by rfl
lemma contrib_hExp_1_251 : contrib hExp (S6.mk 5 1 9 3 1 9) 1 = [(S6.mk 0 2 0 2 1 8, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 0 1 0 8, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 0 2 1 8, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 0 1 0 8, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_252 : contrib hExp (S6.mk 5 1 9 3 7 3) 1 = [(S6.mk 0 2 0 2 7 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 0 1 6 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 0 2 7 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 0 1 6 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_253 : contrib hExp (S6.mk 5 1 9 9 1 3) 1 = [(S6.mk 0 2 0 8 1 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 0 7 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 0 8 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 0 7 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_254 : contrib hExp (S6.mk 5 1 11 3 3 5) 1 = [(S6.mk 0 2 2 2 3 4, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 2 1 2 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 2 2 3 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 2 1 2 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_255 : contrib hExp (S6.mk 5 1 13 3 5 1) 1 = [(S6.mk 0 2 4 2 5 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 4 1 4 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 4 2 5 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 4 1 4 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_256 : contrib hExp (S6.mk 5 1 15 3 1 3) 1 = [(S6.mk 0 2 6 2 1 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 6 1 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 6 2 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 6 1 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 2 3 1 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_257 : contrib hExp (S6.mk 5 2 6 7 2 6) 1 = [(S6.mk 1 1 0 5 0 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_258 : contrib hExp (S6.mk 5 2 6 13 2 0) 1 = [(S6.mk 1 1 0 11 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_259 : contrib hExp (S6.mk 5 2 8 1 4 8) 1 = [] := by rfl
lemma contrib_hExp_1_260 : contrib hExp (S6.mk 5 2 8 1 10 2) 1 = [] := by rfl
lemma contrib_hExp_1_261 : contrib hExp (S6.mk 5 2 8 7 4 2) 1 = [(S6.mk 1 1 2 5 2 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_262 : contrib hExp (S6.mk 5 2 10 1 0 10) 1 = [(S6.mk 0 3 1 0 0 9, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 1 0 0 9, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_263 : contrib hExp (S6.mk 5 2 10 1 6 4) 1 = [(S6.mk 0 3 1 0 6 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 1 0 6 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_264 : contrib hExp (S6.mk 5 2 10 7 0 4) 1 = [(S6.mk 0 3 1 6 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 1 6 0 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_265 : contrib hExp (S6.mk 5 2 12 1 2 6) 1 = [(S6.mk 0 3 3 0 2 5, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 3 0 2 5, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_266 : contrib hExp (S6.mk 5 2 12 7 2 0) 1 = [(S6.mk 1 1 6 5 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_267 : contrib hExp (S6.mk 5 2 14 1 4 2) 1 = [(S6.mk 0 3 5 0 4 1, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 5 0 4 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_268 : contrib hExp (S6.mk 5 2 16 1 0 4) 1 = [(S6.mk 0 3 7 0 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 7 0 0 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_269 : contrib hExp (S6.mk 5 3 7 5 1 7) 1 = [] := by rfl
lemma contrib_hExp_1_270 : contrib hExp (S6.mk 5 3 7 5 7 1) 1 = [(S6.mk 1 2 1 3 5 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_271 : contrib hExp (S6.mk 5 3 7 11 1 1) 1 = [] := by rfl
lemma contrib_hExp_1_272 : contrib hExp (S6.mk 5 3 9 5 3 3) 1 = [(S6.mk 0 4 0 4 3 2, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 3 3 1 3, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 0 3 2 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 0 4 3 2, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 0 3 2 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_273 : contrib hExp (S6.mk 5 3 13 5 1 1) 1 = [(S6.mk 0 4 4 4 1 0, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 4 3 0 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 4 4 1 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 4 3 0 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_274 : contrib hExp (S6.mk 5 4 6 3 4 6) 1 = [(S6.mk 1 3 0 1 2 6, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_275 : contrib hExp (S6.mk 5 4 6 3 10 0) 1 = [(S6.mk 1 3 0 1 8 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_276 : contrib hExp (S6.mk 5 4 6 9 4 0) 1 = [(S6.mk 1 3 0 7 2 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_277 : contrib hExp (S6.mk 5 4 8 3 6 2) 1 = [(S6.mk 1 3 2 1 4 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_278 : contrib hExp (S6.mk 5 4 10 3 2 4) 1 = [(S6.mk 0 5 1 2 2 3, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 3 4 1 0 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 4 1 1 1 3, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 1 2 2 3, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 4 1 1 1 3, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_279 : contrib hExp (S6.mk 5 4 12 3 4 0) 1 = [(S6.mk 1 3 6 1 2 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_280 : contrib hExp (S6.mk 5 4 14 3 0 2) 1 = [(S6.mk 0 5 5 2 0 1, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 5 2 0 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 5 2 1 0 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_281 : contrib hExp (S6.mk 5 5 7 1 3 7) 1 = [] := by rfl
lemma contrib_hExp_1_282 : contrib hExp (S6.mk 5 5 7 1 9 1) 1 = [] := by rfl
lemma contrib_hExp_1_283 : contrib hExp (S6.mk 5 5 7 7 3 1) 1 = [(S6.mk 1 4 1 5 1 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_284 : contrib hExp (S6.mk 5 5 9 1 5 3) 1 = [(S6.mk 0 6 0 0 5 2, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 6 0 0 5 2, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_285 : contrib hExp (S6.mk 5 5 11 1 1 5) 1 = [(S6.mk 0 6 2 0 1 4, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 6 2 0 1 4, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_286 : contrib hExp (S6.mk 5 5 13 1 3 1) 1 = [(S6.mk 0 6 4 0 3 0, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 6 4 0 3 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_287 : contrib hExp (S6.mk 5 6 6 5 0 6) 1 = [] := by rfl
lemma contrib_hExp_1_288 : contrib hExp (S6.mk 5 6 6 5 6 0) 1 = [(S6.mk 1 5 0 3 4 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_289 : contrib hExp (S6.mk 5 6 8 5 2 2) 1 = [(S6.mk 1 5 2 3 0 2, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_290 : contrib hExp (S6.mk 5 6 12 5 0 0) 1 = [] := by rfl
lemma contrib_hExp_1_291 : contrib hExp (S6.mk 5 7 7 3 5 1) 1 = [(S6.mk 1 6 1 1 3 1, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_292 : contrib hExp (S6.mk 5 7 9 3 1 3) 1 = [(S6.mk 0 8 0 2 1 2, 8, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 7 0 1 0 2, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 8 0 2 1 2, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 7 0 1 0 2, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_293 : contrib hExp (S6.mk 5 8 6 1 2 6) 1 = [] := by rfl
lemma contrib_hExp_1_294 : contrib hExp (S6.mk 5 8 6 1 8 0) 1 = [] := by rfl
lemma contrib_hExp_1_295 : contrib hExp (S6.mk 5 8 6 7 2 0) 1 = [(S6.mk 1 7 0 5 0 0, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_296 : contrib hExp (S6.mk 5 8 8 1 4 2) 1 = [] := by rfl
lemma contrib_hExp_1_297 : contrib hExp (S6.mk 5 8 12 1 2 0) 1 = [] := by rfl
lemma contrib_hExp_1_298 : contrib hExp (S6.mk 5 9 7 5 1 1) 1 = [] := by rfl
lemma contrib_hExp_1_299 : contrib hExp (S6.mk 5 10 6 3 4 0) 1 = [(S6.mk 1 9 0 1 2 0, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_300 : contrib hExp (S6.mk 5 10 8 3 0 2) 1 = [] := by rfl
lemma contrib_hExp_1_301 : contrib hExp (S6.mk 5 11 7 1 3 1) 1 = [] := by rfl
lemma contrib_hExp_1_302 : contrib hExp (S6.mk 5 14 6 1 2 0) 1 = [] := by rfl
lemma contrib_hExp_1_303 : contrib hExp (S6.mk 6 0 7 0 4 11) 1 = [] := by rfl
lemma contrib_hExp_1_304 : contrib hExp (S6.mk 6 0 7 0 10 5) 1 = [] := by rfl
lemma contrib_hExp_1_305 : contrib hExp (S6.mk 6 0 7 6 4 5) 1 = [] := by rfl
lemma contrib_hExp_1_306 : contrib hExp (S6.mk 6 0 9 0 0 13) 1 = [] := by rfl
lemma contrib_hExp_1_307 : contrib hExp (S6.mk 6 0 9 0 6 7) 1 = [] := by rfl
lemma contrib_hExp_1_308 : contrib hExp (S6.mk 6 0 9 0 12 1) 1 = [] := by rfl
lemma contrib_hExp_1_309 : contrib hExp (S6.mk 6 0 9 6 0 7) 1 = [(S6.mk 1 1 0 5 0 6, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 0 5 0 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_310 : contrib hExp (S6.mk 6 0 9 6 6 1) 1 = [(S6.mk 1 1 0 5 6 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 0 5 6 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_311 : contrib hExp (S6.mk 6 0 9 12 0 1) 1 = [(S6.mk 1 1 0 11 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 0 11 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_312 : contrib hExp (S6.mk 6 0 11 0 2 9) 1 = [] := by rfl
lemma contrib_hExp_1_313 : contrib hExp (S6.mk 6 0 11 0 8 3) 1 = [] := by rfl
lemma contrib_hExp_1_314 : contrib hExp (S6.mk 6 0 11 6 2 3) 1 = [(S6.mk 1 1 2 5 2 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 2 5 2 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_315 : contrib hExp (S6.mk 6 0 13 0 4 5) 1 = [] := by rfl
lemma contrib_hExp_1_316 : contrib hExp (S6.mk 6 0 15 0 0 7) 1 = [] := by rfl
lemma contrib_hExp_1_317 : contrib hExp (S6.mk 6 0 15 0 6 1) 1 = [] := by rfl
lemma contrib_hExp_1_318 : contrib hExp (S6.mk 6 0 15 6 0 1) 1 = [(S6.mk 1 1 6 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 6 5 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_319 : contrib hExp (S6.mk 6 0 17 0 2 3) 1 = [] := by rfl
lemma contrib_hExp_1_320 : contrib hExp (S6.mk 6 0 21 0 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_321 : contrib hExp (S6.mk 6 1 6 4 7 4) 1 = [] := by rfl
lemma contrib_hExp_1_322 : contrib hExp (S6.mk 6 1 8 4 3 6) 1 = [] := by rfl
lemma contrib_hExp_1_323 : contrib hExp (S6.mk 6 1 8 4 9 0) 1 = [] := by rfl
lemma contrib_hExp_1_324 : contrib hExp (S6.mk 6 1 8 10 3 0) 1 = [] := by rfl
lemma contrib_hExp_1_325 : contrib hExp (S6.mk 6 1 10 4 5 2) 1 = [(S6.mk 1 2 1 3 5 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 2 4 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 1 3 5 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 2 4 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_326 : contrib hExp (S6.mk 6 1 12 4 1 4) 1 = [(S6.mk 1 2 3 3 1 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 3 2 0 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 3 3 1 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 3 2 0 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 0 2 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_327 : contrib hExp (S6.mk 6 1 14 4 3 0) 1 = [] := by rfl
lemma contrib_hExp_1_328 : contrib hExp (S6.mk 6 2 9 2 2 7) 1 = [(S6.mk 1 3 0 1 2 6, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 3 0 0 7, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 0 0 1 6, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 3 0 1 2 6, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 0 0 1 6, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_329 : contrib hExp (S6.mk 6 2 9 2 8 1) 1 = [(S6.mk 1 3 0 1 8 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 3 0 6 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 0 0 7 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 3 0 1 8 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 0 0 7 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_330 : contrib hExp (S6.mk 6 2 9 8 2 1) 1 = [(S6.mk 1 3 0 7 2 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 3 6 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 0 6 1 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 3 0 7 2 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 0 6 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_331 : contrib hExp (S6.mk 6 2 15 2 2 1) 1 = [(S6.mk 1 3 6 1 2 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 9 0 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 6 0 1 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 3 6 1 2 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 6 0 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_332 : contrib hExp (S6.mk 6 3 10 0 1 8) 1 = [] := by rfl
lemma contrib_hExp_1_333 : contrib hExp (S6.mk 6 3 10 6 1 2) 1 = [(S6.mk 1 4 1 5 1 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 4 3 1 4 0 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 4 1 5 1 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 3 1 4 0 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_334 : contrib hExp (S6.mk 6 3 16 0 1 2) 1 = [] := by rfl
lemma contrib_hExp_1_335 : contrib hExp (S6.mk 6 4 11 4 0 3) 1 = [(S6.mk 1 5 2 3 0 2, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 5 2 3 0 2, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_336 : contrib hExp (S6.mk 6 5 8 2 1 6) 1 = [] := by rfl
lemma contrib_hExp_1_337 : contrib hExp (S6.mk 6 5 8 8 1 0) 1 = [] := by rfl
lemma contrib_hExp_1_338 : contrib hExp (S6.mk 6 5 14 2 1 0) 1 = [] := by rfl
lemma contrib_hExp_1_339 : contrib hExp (S6.mk 6 6 9 0 0 7) 1 = [] := by rfl
lemma contrib_hExp_1_340 : contrib hExp (S6.mk 6 6 9 6 0 1) 1 = [(S6.mk 1 7 0 5 0 0, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 7 0 5 0 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_341 : contrib hExp (S6.mk 6 8 9 2 2 1) 1 = [(S6.mk 1 9 0 1 2 0, 9, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 7 3 0 0 1, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 8 0 0 1 0, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 9 0 1 2 0, 9, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 8 0 0 1 0, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_342 : contrib hExp (S6.mk 7 0 6 1 6 8) 1 = [] := by rfl
lemma contrib_hExp_1_343 : contrib hExp (S6.mk 7 0 6 1 12 2) 1 = [] := by rfl
lemma contrib_hExp_1_344 : contrib hExp (S6.mk 7 0 6 7 6 2) 1 = [] := by rfl
lemma contrib_hExp_1_345 : contrib hExp (S6.mk 7 0 8 1 2 10) 1 = [] := by rfl
lemma contrib_hExp_1_346 : contrib hExp (S6.mk 7 0 8 1 8 4) 1 = [] := by rfl
lemma contrib_hExp_1_347 : contrib hExp (S6.mk 7 0 8 7 2 4) 1 = [] := by rfl
lemma contrib_hExp_1_348 : contrib hExp (S6.mk 7 0 10 1 4 6) 1 = [(S6.mk 2 1 1 0 4 5, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 1 0 4 5, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_349 : contrib hExp (S6.mk 7 0 10 1 10 0) 1 = [] := by rfl
lemma contrib_hExp_1_350 : contrib hExp (S6.mk 7 0 10 7 4 0) 1 = [] := by rfl
lemma contrib_hExp_1_351 : contrib hExp (S6.mk 7 0 12 1 0 8) 1 = [(S6.mk 2 1 3 0 0 7, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 3 0 0 7, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_352 : contrib hExp (S6.mk 7 0 12 1 6 2) 1 = [(S6.mk 2 1 3 0 6 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 3 0 6 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_353 : contrib hExp (S6.mk 7 0 12 7 0 2) 1 = [(S6.mk 2 1 3 6 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 3 6 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 1 0 5 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_354 : contrib hExp (S6.mk 7 0 14 1 2 4) 1 = [(S6.mk 2 1 5 0 2 3, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 5 0 2 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_355 : contrib hExp (S6.mk 7 0 16 1 4 0) 1 = [] := by rfl
lemma contrib_hExp_1_356 : contrib hExp (S6.mk 7 1 9 5 1 5) 1 = [(S6.mk 0 1 3 4 0 5, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 0 4 1 4, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 3 4 0 5, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 0 3 0 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 0 4 1 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 0 3 0 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_357 : contrib hExp (S6.mk 7 1 11 5 3 1) 1 = [(S6.mk 0 1 5 4 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 2 4 3 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 5 4 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 2 3 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 2 4 3 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 2 3 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_358 : contrib hExp (S6.mk 7 2 6 3 2 8) 1 = [(S6.mk 0 2 0 2 1 8, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 0 2 1 8, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 0 1 0 8, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_359 : contrib hExp (S6.mk 7 2 6 3 8 2) 1 = [(S6.mk 0 2 0 2 7 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 0 2 7 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 0 1 6 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_360 : contrib hExp (S6.mk 7 2 6 9 2 2) 1 = [(S6.mk 0 2 0 8 1 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 0 8 1 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 0 7 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_361 : contrib hExp (S6.mk 7 2 8 3 4 4) 1 = [(S6.mk 0 2 2 2 3 4, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 2 2 3 4, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 2 1 2 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_362 : contrib hExp (S6.mk 7 2 10 3 6 0) 1 = [(S6.mk 0 2 4 2 5 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 4 2 5 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 4 1 4 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_363 : contrib hExp (S6.mk 7 2 12 3 2 2) 1 = [(S6.mk 0 2 6 2 1 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 3 2 2 1, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 6 2 1 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 6 1 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 2 3 1 1 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 3 2 2 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 2 3 1 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 7 3 0 1 2 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_364 : contrib hExp (S6.mk 7 3 7 1 1 9) 1 = [(S6.mk 0 3 1 0 0 9, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 1 0 0 9, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_365 : contrib hExp (S6.mk 7 3 9 1 3 5) 1 = [(S6.mk 0 3 3 0 2 5, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 4 0 0 3 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 3 0 2 5, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 2 4 0 0 3 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_366 : contrib hExp (S6.mk 7 3 11 1 5 1) 1 = [(S6.mk 0 3 5 0 4 1, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 4 2 0 5 0, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 5 0 4 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 2 4 2 0 5 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_367 : contrib hExp (S6.mk 7 3 13 1 1 3) 1 = [(S6.mk 0 3 7 0 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 4 4 0 1 2, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 7 0 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 2 4 4 0 1 2, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_368 : contrib hExp (S6.mk 7 4 6 5 4 2) 1 = [(S6.mk 0 4 0 4 3 2, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 0 4 3 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 0 3 2 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_369 : contrib hExp (S6.mk 7 4 10 5 2 0) 1 = [(S6.mk 0 4 4 4 1 0, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 4 4 1 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 4 3 0 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_370 : contrib hExp (S6.mk 7 5 11 3 1 1) 1 = [(S6.mk 0 5 5 2 0 1, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 6 2 2 1 0, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 5 2 0 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 5 2 1 0 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 6 2 2 1 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 5 2 1 0 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_371 : contrib hExp (S6.mk 7 6 6 1 6 2) 1 = [(S6.mk 0 6 0 0 5 2, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 6 0 0 5 2, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_372 : contrib hExp (S6.mk 7 6 8 1 2 4) 1 = [(S6.mk 0 6 2 0 1 4, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 6 2 0 1 4, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_373 : contrib hExp (S6.mk 8 0 7 2 4 7) 1 = [] := by rfl
lemma contrib_hExp_1_374 : contrib hExp (S6.mk 8 0 7 2 10 1) 1 = [] := by rfl
lemma contrib_hExp_1_375 : contrib hExp (S6.mk 8 0 7 8 4 1) 1 = [] := by rfl
lemma contrib_hExp_1_376 : contrib hExp (S6.mk 8 1 6 6 1 6) 1 = [(S6.mk 1 1 0 5 0 6, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 0 5 0 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_377 : contrib hExp (S6.mk 8 1 6 6 7 0) 1 = [(S6.mk 1 1 0 5 6 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 0 5 6 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_378 : contrib hExp (S6.mk 8 1 6 12 1 0) 1 = [(S6.mk 1 1 0 11 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 0 11 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_379 : contrib hExp (S6.mk 8 1 8 6 3 2) 1 = [(S6.mk 1 1 2 5 2 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 2 5 2 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_380 : contrib hExp (S6.mk 8 1 12 6 1 0) 1 = [(S6.mk 1 1 6 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 6 5 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_381 : contrib hExp (S6.mk 8 3 6 2 3 6) 1 = [(S6.mk 1 3 0 1 2 6, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 3 0 1 2 6, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 0 0 1 6, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_382 : contrib hExp (S6.mk 8 3 6 2 9 0) 1 = [(S6.mk 1 3 0 1 8 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 3 0 1 8 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 0 0 7 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_383 : contrib hExp (S6.mk 8 3 6 8 3 0) 1 = [(S6.mk 1 3 0 7 2 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 3 0 7 2 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 0 6 1 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_384 : contrib hExp (S6.mk 8 5 6 4 5 0) 1 = [(S6.mk 1 5 0 3 4 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 5 0 3 4 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 4 0 2 3 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_385 : contrib hExp (S6.mk 8 5 8 4 1 2) 1 = [(S6.mk 1 5 2 3 0 2, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 5 2 3 0 2, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_386 : contrib hExp (S6.mk 10 0 7 4 4 3) 1 = [(S6.mk 0 1 1 4 4 3, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_387 : contrib hExp (S6.mk 10 0 9 4 0 5) 1 = [(S6.mk 0 1 3 4 0 5, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 0 3 0 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 0 3 0 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_388 : contrib hExp (S6.mk 10 0 11 4 2 1) 1 = [(S6.mk 0 1 5 4 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 2 3 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 2 3 2 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_389 : contrib hExp (S6.mk 10 1 6 2 1 8) 1 = [(S6.mk 0 2 0 2 1 8, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 0 1 0 8, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 0 1 0 8, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_390 : contrib hExp (S6.mk 10 1 6 2 7 2) 1 = [(S6.mk 0 2 0 2 7 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 0 1 6 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 0 1 6 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_391 : contrib hExp (S6.mk 10 1 6 8 1 2) 1 = [(S6.mk 0 2 0 8 1 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 0 7 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 0 7 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_392 : contrib hExp (S6.mk 10 1 8 2 3 4) 1 = [(S6.mk 0 2 2 2 3 4, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 2 1 2 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 2 1 2 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_393 : contrib hExp (S6.mk 10 1 10 2 5 0) 1 = [(S6.mk 0 2 4 2 5 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 4 1 4 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 4 1 4 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_394 : contrib hExp (S6.mk 10 1 12 2 1 2) 1 = [(S6.mk 0 2 6 2 1 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 6 1 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 2 3 1 1 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 1 6 1 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 1 3 0 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 2 3 1 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 1 3 0 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 10 2 0 0 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_395 : contrib hExp (S6.mk 10 2 7 0 0 9) 1 = [(S6.mk 0 3 1 0 0 9, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_396 : contrib hExp (S6.mk 10 2 7 0 6 3) 1 = [(S6.mk 0 3 1 0 6 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_397 : contrib hExp (S6.mk 10 2 7 6 0 3) 1 = [(S6.mk 0 3 1 6 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_398 : contrib hExp (S6.mk 10 2 9 0 2 5) 1 = [(S6.mk 0 3 3 0 2 5, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_399 : contrib hExp (S6.mk 10 2 11 0 4 1) 1 = [(S6.mk 0 3 5 0 4 1, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_400 : contrib hExp (S6.mk 10 3 6 4 3 2) 1 = [(S6.mk 0 4 0 4 3 2, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 0 3 2 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 0 3 2 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 0 2 1 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_401 : contrib hExp (S6.mk 10 3 10 4 1 0) 1 = [(S6.mk 0 4 4 4 1 0, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 4 3 0 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 4 3 0 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_402 : contrib hExp (S6.mk 10 4 7 2 2 3) 1 = [(S6.mk 0 5 1 2 2 3, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 4 1 1 1 3, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 4 1 1 1 3, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 3 1 0 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_403 : contrib hExp (S6.mk 10 4 11 2 0 1) 1 = [(S6.mk 0 5 5 2 0 1, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 5 2 1 0 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 5 2 1 0 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_404 : contrib hExp (S6.mk 10 5 6 0 5 2) 1 = [(S6.mk 0 6 0 0 5 2, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_405 : contrib hExp (S6.mk 10 5 8 0 1 4) 1 = [(S6.mk 0 6 2 0 1 4, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_406 : contrib hExp (S6.mk 10 5 10 0 3 0) 1 = [(S6.mk 0 6 4 0 3 0, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_407 : contrib hExp (S6.mk 10 7 6 2 1 2) 1 = [(S6.mk 0 8 0 2 1 2, 8, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 7 0 1 0 2, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 7 0 1 0 2, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_408 : contrib hExp (S6.mk 10 8 7 0 0 3) 1 = [(S6.mk 0 9 1 0 0 3, 9, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_409 : contrib hExp (S6.mk 11 0 6 5 0 6) 1 = [(S6.mk 1 1 0 5 0 6, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_410 : contrib hExp (S6.mk 11 0 6 5 6 0) 1 = [(S6.mk 1 1 0 5 6 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_411 : contrib hExp (S6.mk 11 0 6 11 0 0) 1 = [(S6.mk 1 1 0 11 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_412 : contrib hExp (S6.mk 11 1 7 3 5 1) 1 = [(S6.mk 1 2 1 3 5 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 2 4 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 1 2 4 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_413 : contrib hExp (S6.mk 11 1 9 3 1 3) 1 = [(S6.mk 1 2 3 3 1 3, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 3 2 0 3, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 0 2 1 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 3 2 0 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 1 0 1 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 0 2 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 1 0 1 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_414 : contrib hExp (S6.mk 11 2 6 1 2 6) 1 = [(S6.mk 1 3 0 1 2 6, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 0 0 1 6, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 0 0 1 6, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_415 : contrib hExp (S6.mk 11 2 6 1 8 0) 1 = [(S6.mk 1 3 0 1 8 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 0 0 7 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 0 0 7 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_416 : contrib hExp (S6.mk 11 2 6 7 2 0) 1 = [(S6.mk 1 3 0 7 2 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 0 6 1 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 0 6 1 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 1 0 5 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_417 : contrib hExp (S6.mk 11 2 8 1 4 2) 1 = [(S6.mk 1 3 2 1 4 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 2 0 3 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 2 0 3 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_418 : contrib hExp (S6.mk 11 2 10 1 0 4) 1 = [(S6.mk 1 3 4 1 0 4, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 3 1 0 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 6 3 1 0 0 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_419 : contrib hExp (S6.mk 11 2 12 1 2 0) 1 = [(S6.mk 1 3 6 1 2 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 6 0 1 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 6 0 1 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_420 : contrib hExp (S6.mk 11 3 7 5 1 1) 1 = [(S6.mk 1 4 1 5 1 1, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 3 1 4 0 1, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 3 1 4 0 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_421 : contrib hExp (S6.mk 11 4 8 3 0 2) 1 = [(S6.mk 1 5 2 3 0 2, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_422 : contrib hExp (S6.mk 11 5 7 1 3 1) 1 = [(S6.mk 1 6 1 1 3 1, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 5 1 0 2 1, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 5 1 0 2 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_423 : contrib hExp (S6.mk 11 6 6 5 0 0) 1 = [(S6.mk 1 7 0 5 0 0, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_424 : contrib hExp (S6.mk 11 8 6 1 2 0) 1 = [(S6.mk 1 9 0 1 2 0, 9, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 8 0 0 1 0, 8, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 8 0 0 1 0, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_425 : contrib hExp (S6.mk 12 0 1 0 4 11) 1 = [] := by rfl
lemma contrib_hExp_1_426 : contrib hExp (S6.mk 12 0 1 0 10 5) 1 = [] := by rfl
lemma contrib_hExp_1_427 : contrib hExp (S6.mk 12 0 1 6 4 5) 1 = [] := by rfl
lemma contrib_hExp_1_428 : contrib hExp (S6.mk 12 0 3 0 0 13) 1 = [] := by rfl
lemma contrib_hExp_1_429 : contrib hExp (S6.mk 12 0 3 0 6 7) 1 = [] := by rfl
lemma contrib_hExp_1_430 : contrib hExp (S6.mk 12 0 3 0 12 1) 1 = [] := by rfl
lemma contrib_hExp_1_431 : contrib hExp (S6.mk 12 0 3 6 0 7) 1 = [] := by rfl
lemma contrib_hExp_1_432 : contrib hExp (S6.mk 12 0 3 6 6 1) 1 = [] := by rfl
lemma contrib_hExp_1_433 : contrib hExp (S6.mk 12 0 3 12 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_434 : contrib hExp (S6.mk 12 0 5 0 2 9) 1 = [] := by rfl
lemma contrib_hExp_1_435 : contrib hExp (S6.mk 12 0 5 0 8 3) 1 = [] := by rfl
lemma contrib_hExp_1_436 : contrib hExp (S6.mk 12 0 5 6 2 3) 1 = [] := by rfl
lemma contrib_hExp_1_437 : contrib hExp (S6.mk 12 0 7 0 4 5) 1 = [(S6.mk 2 1 1 0 4 5, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_438 : contrib hExp (S6.mk 12 0 9 0 0 7) 1 = [(S6.mk 2 1 3 0 0 7, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_439 : contrib hExp (S6.mk 12 0 9 0 6 1) 1 = [(S6.mk 2 1 3 0 6 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_440 : contrib hExp (S6.mk 12 0 9 6 0 1) 1 = [(S6.mk 2 1 3 6 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 1 0 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 7 1 0 5 0 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_441 : contrib hExp (S6.mk 12 0 11 0 2 3) 1 = [(S6.mk 2 1 5 0 2 3, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_442 : contrib hExp (S6.mk 12 0 15 0 0 1) 1 = [(S6.mk 2 1 9 0 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_443 : contrib hExp (S6.mk 12 1 0 4 1 10) 1 = [] := by rfl
lemma contrib_hExp_1_444 : contrib hExp (S6.mk 12 1 0 4 7 4) 1 = [] := by rfl
lemma contrib_hExp_1_445 : contrib hExp (S6.mk 12 1 2 4 3 6) 1 = [] := by rfl
lemma contrib_hExp_1_446 : contrib hExp (S6.mk 12 1 2 4 9 0) 1 = [] := by rfl
lemma contrib_hExp_1_447 : contrib hExp (S6.mk 12 1 2 10 3 0) 1 = [] := by rfl
lemma contrib_hExp_1_448 : contrib hExp (S6.mk 12 1 4 4 5 2) 1 = [] := by rfl
lemma contrib_hExp_1_449 : contrib hExp (S6.mk 12 1 6 4 1 4) 1 = [(S6.mk 2 2 0 4 1 4, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 0 3 0 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 0 3 0 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_450 : contrib hExp (S6.mk 12 1 8 4 3 0) 1 = [(S6.mk 2 2 2 4 3 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 2 3 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 2 3 2 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_451 : contrib hExp (S6.mk 12 2 1 2 0 11) 1 = [] := by rfl
lemma contrib_hExp_1_452 : contrib hExp (S6.mk 12 2 3 2 2 7) 1 = [] := by rfl
lemma contrib_hExp_1_453 : contrib hExp (S6.mk 12 2 3 2 8 1) 1 = [] := by rfl
lemma contrib_hExp_1_454 : contrib hExp (S6.mk 12 2 3 8 2 1) 1 = [] := by rfl
lemma contrib_hExp_1_455 : contrib hExp (S6.mk 12 2 5 2 4 3) 1 = [] := by rfl
lemma contrib_hExp_1_456 : contrib hExp (S6.mk 12 2 9 2 2 1) 1 = [(S6.mk 2 3 3 2 2 1, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 2 3 1 1 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 7 3 0 1 2 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 2 3 1 1 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 1 3 0 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 10 2 0 0 1 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 7 3 0 1 2 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 10 2 0 0 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_457 : contrib hExp (S6.mk 12 3 0 0 3 10) 1 = [] := by rfl
lemma contrib_hExp_1_458 : contrib hExp (S6.mk 12 3 0 0 9 4) 1 = [] := by rfl
lemma contrib_hExp_1_459 : contrib hExp (S6.mk 12 3 0 6 3 4) 1 = [] := by rfl
lemma contrib_hExp_1_460 : contrib hExp (S6.mk 12 3 2 0 5 6) 1 = [] := by rfl
lemma contrib_hExp_1_461 : contrib hExp (S6.mk 12 3 2 0 11 0) 1 = [] := by rfl
lemma contrib_hExp_1_462 : contrib hExp (S6.mk 12 3 2 6 5 0) 1 = [] := by rfl
lemma contrib_hExp_1_463 : contrib hExp (S6.mk 12 3 4 0 1 8) 1 = [] := by rfl
lemma contrib_hExp_1_464 : contrib hExp (S6.mk 12 3 4 0 7 2) 1 = [] := by rfl
lemma contrib_hExp_1_465 : contrib hExp (S6.mk 12 3 4 6 1 2) 1 = [] := by rfl
lemma contrib_hExp_1_466 : contrib hExp (S6.mk 12 3 6 0 3 4) 1 = [(S6.mk 2 4 0 0 3 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_467 : contrib hExp (S6.mk 12 3 8 0 5 0) 1 = [(S6.mk 2 4 2 0 5 0, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_468 : contrib hExp (S6.mk 12 3 10 0 1 2) 1 = [(S6.mk 2 4 4 0 1 2, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_469 : contrib hExp (S6.mk 12 4 1 4 2 5) 1 = [] := by rfl
lemma contrib_hExp_1_470 : contrib hExp (S6.mk 12 4 3 4 4 1) 1 = [] := by rfl
lemma contrib_hExp_1_471 : contrib hExp (S6.mk 12 4 5 4 0 3) 1 = [] := by rfl
lemma contrib_hExp_1_472 : contrib hExp (S6.mk 12 5 0 2 5 4) 1 = [] := by rfl
lemma contrib_hExp_1_473 : contrib hExp (S6.mk 12 5 2 2 1 6) 1 = [] := by rfl
lemma contrib_hExp_1_474 : contrib hExp (S6.mk 12 5 2 2 7 0) 1 = [] := by rfl
lemma contrib_hExp_1_475 : contrib hExp (S6.mk 12 5 2 8 1 0) 1 = [] := by rfl
lemma contrib_hExp_1_476 : contrib hExp (S6.mk 12 5 4 2 3 2) 1 = [] := by rfl
lemma contrib_hExp_1_477 : contrib hExp (S6.mk 12 5 8 2 1 0) 1 = [(S6.mk 2 6 2 2 1 0, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 5 2 1 0 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 5 2 1 0 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_478 : contrib hExp (S6.mk 12 6 1 0 4 5) 1 = [] := by rfl
lemma contrib_hExp_1_479 : contrib hExp (S6.mk 12 6 3 0 0 7) 1 = [] := by rfl
lemma contrib_hExp_1_480 : contrib hExp (S6.mk 12 6 3 0 6 1) 1 = [] := by rfl
lemma contrib_hExp_1_481 : contrib hExp (S6.mk 12 6 3 6 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_482 : contrib hExp (S6.mk 12 6 5 0 2 3) 1 = [] := by rfl
lemma contrib_hExp_1_483 : contrib hExp (S6.mk 12 6 9 0 0 1) 1 = [(S6.mk 2 7 3 0 0 1, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_484 : contrib hExp (S6.mk 12 7 0 4 1 4) 1 = [] := by rfl
lemma contrib_hExp_1_485 : contrib hExp (S6.mk 12 7 2 4 3 0) 1 = [] := by rfl
lemma contrib_hExp_1_486 : contrib hExp (S6.mk 12 8 1 2 0 5) 1 = [] := by rfl
lemma contrib_hExp_1_487 : contrib hExp (S6.mk 12 8 3 2 2 1) 1 = [] := by rfl
lemma contrib_hExp_1_488 : contrib hExp (S6.mk 12 9 0 0 3 4) 1 = [] := by rfl
lemma contrib_hExp_1_489 : contrib hExp (S6.mk 12 9 2 0 5 0) 1 = [] := by rfl
lemma contrib_hExp_1_490 : contrib hExp (S6.mk 12 9 4 0 1 2) 1 = [] := by rfl
lemma contrib_hExp_1_491 : contrib hExp (S6.mk 12 11 2 2 1 0) 1 = [] := by rfl
lemma contrib_hExp_1_492 : contrib hExp (S6.mk 12 12 3 0 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_493 : contrib hExp (S6.mk 13 0 0 1 6 8) 1 = [] := by rfl
lemma contrib_hExp_1_494 : contrib hExp (S6.mk 13 0 0 1 12 2) 1 = [] := by rfl
lemma contrib_hExp_1_495 : contrib hExp (S6.mk 13 0 0 7 0 8) 1 = [] := by rfl
lemma contrib_hExp_1_496 : contrib hExp (S6.mk 13 0 0 7 6 2) 1 = [] := by rfl
lemma contrib_hExp_1_497 : contrib hExp (S6.mk 13 0 2 1 2 10) 1 = [] := by rfl
lemma contrib_hExp_1_498 : contrib hExp (S6.mk 13 0 2 1 8 4) 1 = [] := by rfl
lemma contrib_hExp_1_499 : contrib hExp (S6.mk 13 0 2 7 2 4) 1 = [] := by rfl
lemma contrib_hExp_1_500 : contrib hExp (S6.mk 13 0 4 1 4 6) 1 = [] := by rfl
lemma contrib_hExp_1_501 : contrib hExp (S6.mk 13 0 4 1 10 0) 1 = [] := by rfl
lemma contrib_hExp_1_502 : contrib hExp (S6.mk 13 0 4 7 4 0) 1 = [] := by rfl
lemma contrib_hExp_1_503 : contrib hExp (S6.mk 13 0 6 1 0 8) 1 = [(S6.mk 3 1 0 1 0 8, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_504 : contrib hExp (S6.mk 13 0 6 1 6 2) 1 = [(S6.mk 3 1 0 1 6 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_505 : contrib hExp (S6.mk 13 0 6 7 0 2) 1 = [(S6.mk 3 1 0 7 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_506 : contrib hExp (S6.mk 13 0 8 1 2 4) 1 = [(S6.mk 3 1 2 1 2 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_507 : contrib hExp (S6.mk 13 0 10 1 4 0) 1 = [(S6.mk 3 1 4 1 4 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_508 : contrib hExp (S6.mk 13 0 12 1 0 2) 1 = [(S6.mk 3 1 6 1 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 1 3 0 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 8 1 3 0 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_509 : contrib hExp (S6.mk 13 1 1 5 5 3) 1 = [] := by rfl
lemma contrib_hExp_1_510 : contrib hExp (S6.mk 13 1 3 5 1 5) 1 = [] := by rfl
lemma contrib_hExp_1_511 : contrib hExp (S6.mk 13 1 5 5 3 1) 1 = [] := by rfl
lemma contrib_hExp_1_512 : contrib hExp (S6.mk 13 2 0 3 2 8) 1 = [] := by rfl
lemma contrib_hExp_1_513 : contrib hExp (S6.mk 13 2 0 3 8 2) 1 = [] := by rfl
lemma contrib_hExp_1_514 : contrib hExp (S6.mk 13 2 0 9 2 2) 1 = [] := by rfl
lemma contrib_hExp_1_515 : contrib hExp (S6.mk 13 2 2 3 4 4) 1 = [] := by rfl
lemma contrib_hExp_1_516 : contrib hExp (S6.mk 13 2 4 3 0 6) 1 = [] := by rfl
lemma contrib_hExp_1_517 : contrib hExp (S6.mk 13 2 4 3 6 0) 1 = [] := by rfl
lemma contrib_hExp_1_518 : contrib hExp (S6.mk 13 2 4 9 0 0) 1 = [] := by rfl
lemma contrib_hExp_1_519 : contrib hExp (S6.mk 13 2 6 3 2 2) 1 = [(S6.mk 3 3 0 3 2 2, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 0 2 1 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 0 2 1 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 1 0 1 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_520 : contrib hExp (S6.mk 13 2 10 3 0 0) 1 = [(S6.mk 3 3 4 3 0 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_521 : contrib hExp (S6.mk 13 3 1 1 1 9) 1 = [] := by rfl
lemma contrib_hExp_1_522 : contrib hExp (S6.mk 13 3 1 1 7 3) 1 = [] := by rfl
lemma contrib_hExp_1_523 : contrib hExp (S6.mk 13 3 1 7 1 3) 1 = [] := by rfl
lemma contrib_hExp_1_524 : contrib hExp (S6.mk 13 3 3 1 3 5) 1 = [] := by rfl
lemma contrib_hExp_1_525 : contrib hExp (S6.mk 13 3 5 1 5 1) 1 = [] := by rfl
lemma contrib_hExp_1_526 : contrib hExp (S6.mk 13 3 7 1 1 3) 1 = [(S6.mk 3 4 1 1 1 3, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 3 1 0 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 6 3 1 0 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_527 : contrib hExp (S6.mk 13 4 0 5 4 2) 1 = [] := by rfl
lemma contrib_hExp_1_528 : contrib hExp (S6.mk 13 4 2 5 0 4) 1 = [] := by rfl
lemma contrib_hExp_1_529 : contrib hExp (S6.mk 13 4 4 5 2 0) 1 = [] := by rfl
lemma contrib_hExp_1_530 : contrib hExp (S6.mk 13 5 1 3 3 3) 1 = [] := by rfl
lemma contrib_hExp_1_531 : contrib hExp (S6.mk 13 5 5 3 1 1) 1 = [] := by rfl
lemma contrib_hExp_1_532 : contrib hExp (S6.mk 13 6 0 1 0 8) 1 = [] := by rfl
lemma contrib_hExp_1_533 : contrib hExp (S6.mk 13 6 0 1 6 2) 1 = [] := by rfl
lemma contrib_hExp_1_534 : contrib hExp (S6.mk 13 6 0 7 0 2) 1 = [] := by rfl
lemma contrib_hExp_1_535 : contrib hExp (S6.mk 13 6 2 1 2 4) 1 = [] := by rfl
lemma contrib_hExp_1_536 : contrib hExp (S6.mk 13 6 4 1 4 0) 1 = [] := by rfl
lemma contrib_hExp_1_537 : contrib hExp (S6.mk 13 6 6 1 0 2) 1 = [(S6.mk 3 7 0 1 0 2, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_538 : contrib hExp (S6.mk 13 8 0 3 2 2) 1 = [] := by rfl
lemma contrib_hExp_1_539 : contrib hExp (S6.mk 13 8 4 3 0 0) 1 = [] := by rfl
lemma contrib_hExp_1_540 : contrib hExp (S6.mk 13 9 1 1 1 3) 1 = [] := by rfl
lemma contrib_hExp_1_541 : contrib hExp (S6.mk 13 12 0 1 0 2) 1 = [] := by rfl
lemma contrib_hExp_1_542 : contrib hExp (S6.mk 14 0 1 2 4 7) 1 = [] := by rfl
lemma contrib_hExp_1_543 : contrib hExp (S6.mk 14 0 1 2 10 1) 1 = [] := by rfl
lemma contrib_hExp_1_544 : contrib hExp (S6.mk 14 0 1 8 4 1) 1 = [] := by rfl
lemma contrib_hExp_1_545 : contrib hExp (S6.mk 14 0 3 2 0 9) 1 = [] := by rfl
lemma contrib_hExp_1_546 : contrib hExp (S6.mk 14 0 3 2 6 3) 1 = [] := by rfl
lemma contrib_hExp_1_547 : contrib hExp (S6.mk 14 0 3 8 0 3) 1 = [] := by rfl
lemma contrib_hExp_1_548 : contrib hExp (S6.mk 14 0 5 2 2 5) 1 = [] := by rfl
lemma contrib_hExp_1_549 : contrib hExp (S6.mk 14 0 7 2 4 1) 1 = [(S6.mk 4 1 1 2 4 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_550 : contrib hExp (S6.mk 14 0 9 2 0 3) 1 = [(S6.mk 4 1 3 2 0 3, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 1 0 1 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 9 1 0 1 0 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_551 : contrib hExp (S6.mk 14 1 0 0 1 12) 1 = [] := by rfl
lemma contrib_hExp_1_552 : contrib hExp (S6.mk 14 1 0 0 7 6) 1 = [] := by rfl
lemma contrib_hExp_1_553 : contrib hExp (S6.mk 14 1 0 0 13 0) 1 = [] := by rfl
lemma contrib_hExp_1_554 : contrib hExp (S6.mk 14 1 0 6 1 6) 1 = [] := by rfl
lemma contrib_hExp_1_555 : contrib hExp (S6.mk 14 1 0 6 7 0) 1 = [] := by rfl
lemma contrib_hExp_1_556 : contrib hExp (S6.mk 14 1 0 12 1 0) 1 = [] := by rfl
lemma contrib_hExp_1_557 : contrib hExp (S6.mk 14 1 2 0 3 8) 1 = [] := by rfl
lemma contrib_hExp_1_558 : contrib hExp (S6.mk 14 1 2 0 9 2) 1 = [] := by rfl
lemma contrib_hExp_1_559 : contrib hExp (S6.mk 14 1 2 6 3 2) 1 = [] := by rfl
lemma contrib_hExp_1_560 : contrib hExp (S6.mk 14 1 4 0 5 4) 1 = [] := by rfl
lemma contrib_hExp_1_561 : contrib hExp (S6.mk 14 1 6 0 1 6) 1 = [(S6.mk 4 2 0 0 1 6, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_562 : contrib hExp (S6.mk 14 1 6 0 7 0) 1 = [(S6.mk 4 2 0 0 7 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_563 : contrib hExp (S6.mk 14 1 6 6 1 0) 1 = [(S6.mk 4 2 0 6 1 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 1 0 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 7 1 0 5 0 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_564 : contrib hExp (S6.mk 14 1 8 0 3 2) 1 = [(S6.mk 4 2 2 0 3 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_565 : contrib hExp (S6.mk 14 1 12 0 1 0) 1 = [(S6.mk 4 2 6 0 1 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_566 : contrib hExp (S6.mk 14 2 1 4 0 7) 1 = [] := by rfl
lemma contrib_hExp_1_567 : contrib hExp (S6.mk 14 2 1 4 6 1) 1 = [] := by rfl
lemma contrib_hExp_1_568 : contrib hExp (S6.mk 14 2 1 10 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_569 : contrib hExp (S6.mk 14 2 3 4 2 3) 1 = [] := by rfl
lemma contrib_hExp_1_570 : contrib hExp (S6.mk 14 2 7 4 0 1) 1 = [(S6.mk 4 3 1 4 0 1, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_571 : contrib hExp (S6.mk 14 3 0 2 3 6) 1 = [] := by rfl
lemma contrib_hExp_1_572 : contrib hExp (S6.mk 14 3 0 2 9 0) 1 = [] := by rfl
lemma contrib_hExp_1_573 : contrib hExp (S6.mk 14 3 0 8 3 0) 1 = [] := by rfl
lemma contrib_hExp_1_574 : contrib hExp (S6.mk 14 3 2 2 5 2) 1 = [] := by rfl
lemma contrib_hExp_1_575 : contrib hExp (S6.mk 14 3 4 2 1 4) 1 = [] := by rfl
lemma contrib_hExp_1_576 : contrib hExp (S6.mk 14 3 6 2 3 0) 1 = [(S6.mk 4 4 0 2 3 0, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 3 0 1 2 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 7 3 0 1 2 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 10 2 0 0 1 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_577 : contrib hExp (S6.mk 14 4 1 0 2 7) 1 = [] := by rfl
lemma contrib_hExp_1_578 : contrib hExp (S6.mk 14 4 1 0 8 1) 1 = [] := by rfl
lemma contrib_hExp_1_579 : contrib hExp (S6.mk 14 4 1 6 2 1) 1 = [] := by rfl
lemma contrib_hExp_1_580 : contrib hExp (S6.mk 14 4 3 0 4 3) 1 = [] := by rfl
lemma contrib_hExp_1_581 : contrib hExp (S6.mk 14 4 5 0 0 5) 1 = [] := by rfl
lemma contrib_hExp_1_582 : contrib hExp (S6.mk 14 4 7 0 2 1) 1 = [(S6.mk 4 5 1 0 2 1, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_583 : contrib hExp (S6.mk 14 5 0 4 5 0) 1 = [] := by rfl
lemma contrib_hExp_1_584 : contrib hExp (S6.mk 14 5 2 4 1 2) 1 = [] := by rfl
lemma contrib_hExp_1_585 : contrib hExp (S6.mk 14 6 1 2 4 1) 1 = [] := by rfl
lemma contrib_hExp_1_586 : contrib hExp (S6.mk 14 6 3 2 0 3) 1 = [] := by rfl
lemma contrib_hExp_1_587 : contrib hExp (S6.mk 14 7 0 0 1 6) 1 = [] := by rfl
lemma contrib_hExp_1_588 : contrib hExp (S6.mk 14 7 0 0 7 0) 1 = [] := by rfl
lemma contrib_hExp_1_589 : contrib hExp (S6.mk 14 7 0 6 1 0) 1 = [] := by rfl
lemma contrib_hExp_1_590 : contrib hExp (S6.mk 14 7 2 0 3 2) 1 = [] := by rfl
lemma contrib_hExp_1_591 : contrib hExp (S6.mk 14 7 6 0 1 0) 1 = [(S6.mk 4 8 0 0 1 0, 8, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_592 : contrib hExp (S6.mk 14 8 1 4 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_593 : contrib hExp (S6.mk 14 9 0 2 3 0) 1 = [] := by rfl
lemma contrib_hExp_1_594 : contrib hExp (S6.mk 14 10 1 0 2 1) 1 = [] := by rfl
lemma contrib_hExp_1_595 : contrib hExp (S6.mk 14 13 0 0 1 0) 1 = [] := by rfl
lemma contrib_hExp_1_596 : contrib hExp (S6.mk 15 0 0 3 0 10) 1 = [] := by rfl
lemma contrib_hExp_1_597 : contrib hExp (S6.mk 15 0 0 3 6 4) 1 = [] := by rfl
lemma contrib_hExp_1_598 : contrib hExp (S6.mk 15 0 2 3 2 6) 1 = [] := by rfl
lemma contrib_hExp_1_599 : contrib hExp (S6.mk 15 0 2 3 8 0) 1 = [] := by rfl
lemma contrib_hExp_1_600 : contrib hExp (S6.mk 15 0 2 9 2 0) 1 = [] := by rfl
lemma contrib_hExp_1_601 : contrib hExp (S6.mk 15 0 4 3 4 2) 1 = [] := by rfl
lemma contrib_hExp_1_602 : contrib hExp (S6.mk 15 0 6 3 0 4) 1 = [(S6.mk 5 1 0 3 0 4, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_603 : contrib hExp (S6.mk 15 0 8 3 2 0) 1 = [(S6.mk 5 1 2 3 2 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_604 : contrib hExp (S6.mk 15 1 1 1 5 5) 1 = [] := by rfl
lemma contrib_hExp_1_605 : contrib hExp (S6.mk 15 1 3 1 1 7) 1 = [] := by rfl
lemma contrib_hExp_1_606 : contrib hExp (S6.mk 15 1 3 1 7 1) 1 = [] := by rfl
lemma contrib_hExp_1_607 : contrib hExp (S6.mk 15 1 3 7 1 1) 1 = [] := by rfl
lemma contrib_hExp_1_608 : contrib hExp (S6.mk 15 1 5 1 3 3) 1 = [] := by rfl
lemma contrib_hExp_1_609 : contrib hExp (S6.mk 15 1 9 1 1 1) 1 = [(S6.mk 5 2 3 1 1 1, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 1 3 0 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 10 2 0 0 1 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 8 1 3 0 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 10 2 0 0 1 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_610 : contrib hExp (S6.mk 15 2 0 5 2 4) 1 = [] := by rfl
lemma contrib_hExp_1_611 : contrib hExp (S6.mk 15 2 2 5 4 0) 1 = [] := by rfl
lemma contrib_hExp_1_612 : contrib hExp (S6.mk 15 2 4 5 0 2) 1 = [] := by rfl
lemma contrib_hExp_1_613 : contrib hExp (S6.mk 15 3 1 3 1 5) 1 = [] := by rfl
lemma contrib_hExp_1_614 : contrib hExp (S6.mk 15 3 3 3 3 1) 1 = [] := by rfl
lemma contrib_hExp_1_615 : contrib hExp (S6.mk 15 4 0 1 4 4) 1 = [] := by rfl
lemma contrib_hExp_1_616 : contrib hExp (S6.mk 15 4 2 1 0 6) 1 = [] := by rfl
lemma contrib_hExp_1_617 : contrib hExp (S6.mk 15 4 2 1 6 0) 1 = [] := by rfl
lemma contrib_hExp_1_618 : contrib hExp (S6.mk 15 4 2 7 0 0) 1 = [] := by rfl
lemma contrib_hExp_1_619 : contrib hExp (S6.mk 15 4 4 1 2 2) 1 = [] := by rfl
lemma contrib_hExp_1_620 : contrib hExp (S6.mk 15 4 8 1 0 0) 1 = [(S6.mk 5 5 2 1 0 0, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_621 : contrib hExp (S6.mk 15 6 0 3 0 4) 1 = [] := by rfl
lemma contrib_hExp_1_622 : contrib hExp (S6.mk 15 6 2 3 2 0) 1 = [] := by rfl
lemma contrib_hExp_1_623 : contrib hExp (S6.mk 15 7 3 1 1 1) 1 = [] := by rfl
lemma contrib_hExp_1_624 : contrib hExp (S6.mk 15 10 2 1 0 0) 1 = [] := by rfl
lemma contrib_hExp_1_625 : contrib hExp (S6.mk 16 0 1 4 4 3) 1 = [] := by rfl
lemma contrib_hExp_1_626 : contrib hExp (S6.mk 16 0 3 4 0 5) 1 = [] := by rfl
lemma contrib_hExp_1_627 : contrib hExp (S6.mk 16 0 5 4 2 1) 1 = [] := by rfl
lemma contrib_hExp_1_628 : contrib hExp (S6.mk 16 1 0 2 1 8) 1 = [] := by rfl
lemma contrib_hExp_1_629 : contrib hExp (S6.mk 16 1 0 2 7 2) 1 = [] := by rfl
lemma contrib_hExp_1_630 : contrib hExp (S6.mk 16 1 0 8 1 2) 1 = [] := by rfl
lemma contrib_hExp_1_631 : contrib hExp (S6.mk 16 1 2 2 3 4) 1 = [] := by rfl
lemma contrib_hExp_1_632 : contrib hExp (S6.mk 16 1 4 2 5 0) 1 = [] := by rfl
lemma contrib_hExp_1_633 : contrib hExp (S6.mk 16 1 6 2 1 2) 1 = [(S6.mk 6 2 0 2 1 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 1 0 1 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 9 1 0 1 0 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_634 : contrib hExp (S6.mk 16 2 1 0 0 9) 1 = [] := by rfl
lemma contrib_hExp_1_635 : contrib hExp (S6.mk 16 2 1 0 6 3) 1 = [] := by rfl
lemma contrib_hExp_1_636 : contrib hExp (S6.mk 16 2 1 6 0 3) 1 = [] := by rfl
lemma contrib_hExp_1_637 : contrib hExp (S6.mk 16 2 3 0 2 5) 1 = [] := by rfl
lemma contrib_hExp_1_638 : contrib hExp (S6.mk 16 2 5 0 4 1) 1 = [] := by rfl
lemma contrib_hExp_1_639 : contrib hExp (S6.mk 16 2 7 0 0 3) 1 = [(S6.mk 6 3 1 0 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_640 : contrib hExp (S6.mk 16 3 0 4 3 2) 1 = [] := by rfl
lemma contrib_hExp_1_641 : contrib hExp (S6.mk 16 3 4 4 1 0) 1 = [] := by rfl
lemma contrib_hExp_1_642 : contrib hExp (S6.mk 16 4 1 2 2 3) 1 = [] := by rfl
lemma contrib_hExp_1_643 : contrib hExp (S6.mk 16 4 5 2 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_644 : contrib hExp (S6.mk 16 5 0 0 5 2) 1 = [] := by rfl
lemma contrib_hExp_1_645 : contrib hExp (S6.mk 16 5 2 0 1 4) 1 = [] := by rfl
lemma contrib_hExp_1_646 : contrib hExp (S6.mk 16 5 4 0 3 0) 1 = [] := by rfl
lemma contrib_hExp_1_647 : contrib hExp (S6.mk 16 7 0 2 1 2) 1 = [] := by rfl
lemma contrib_hExp_1_648 : contrib hExp (S6.mk 16 8 1 0 0 3) 1 = [] := by rfl
lemma contrib_hExp_1_649 : contrib hExp (S6.mk 17 0 0 5 0 6) 1 = [] := by rfl
lemma contrib_hExp_1_650 : contrib hExp (S6.mk 17 0 0 5 6 0) 1 = [] := by rfl
lemma contrib_hExp_1_651 : contrib hExp (S6.mk 17 0 0 11 0 0) 1 = [] := by rfl
lemma contrib_hExp_1_652 : contrib hExp (S6.mk 17 0 2 5 2 2) 1 = [] := by rfl
lemma contrib_hExp_1_653 : contrib hExp (S6.mk 17 0 6 5 0 0) 1 = [(S6.mk 7 1 0 5 0 0, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_654 : contrib hExp (S6.mk 17 1 1 3 5 1) 1 = [] := by rfl
lemma contrib_hExp_1_655 : contrib hExp (S6.mk 17 1 3 3 1 3) 1 = [] := by rfl
lemma contrib_hExp_1_656 : contrib hExp (S6.mk 17 2 0 1 2 6) 1 = [] := by rfl
lemma contrib_hExp_1_657 : contrib hExp (S6.mk 17 2 0 1 8 0) 1 = [] := by rfl
lemma contrib_hExp_1_658 : contrib hExp (S6.mk 17 2 0 7 2 0) 1 = [] := by rfl
lemma contrib_hExp_1_659 : contrib hExp (S6.mk 17 2 2 1 4 2) 1 = [] := by rfl
lemma contrib_hExp_1_660 : contrib hExp (S6.mk 17 2 4 1 0 4) 1 = [] := by rfl
lemma contrib_hExp_1_661 : contrib hExp (S6.mk 17 2 6 1 2 0) 1 = [(S6.mk 7 3 0 1 2 0, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 10 2 0 0 1 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 10 2 0 0 1 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_662 : contrib hExp (S6.mk 17 3 1 5 1 1) 1 = [] := by rfl
lemma contrib_hExp_1_663 : contrib hExp (S6.mk 17 4 0 3 4 0) 1 = [] := by rfl
lemma contrib_hExp_1_664 : contrib hExp (S6.mk 17 4 2 3 0 2) 1 = [] := by rfl
lemma contrib_hExp_1_665 : contrib hExp (S6.mk 17 5 1 1 3 1) 1 = [] := by rfl
lemma contrib_hExp_1_666 : contrib hExp (S6.mk 17 6 0 5 0 0) 1 = [] := by rfl
lemma contrib_hExp_1_667 : contrib hExp (S6.mk 17 8 0 1 2 0) 1 = [] := by rfl
lemma contrib_hExp_1_668 : contrib hExp (S6.mk 18 0 1 0 4 5) 1 = [] := by rfl
lemma contrib_hExp_1_669 : contrib hExp (S6.mk 18 0 3 0 0 7) 1 = [] := by rfl
lemma contrib_hExp_1_670 : contrib hExp (S6.mk 18 0 3 0 6 1) 1 = [] := by rfl
lemma contrib_hExp_1_671 : contrib hExp (S6.mk 18 0 3 6 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_672 : contrib hExp (S6.mk 18 0 5 0 2 3) 1 = [] := by rfl
lemma contrib_hExp_1_673 : contrib hExp (S6.mk 18 0 9 0 0 1) 1 = [(S6.mk 8 1 3 0 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_674 : contrib hExp (S6.mk 18 1 0 4 1 4) 1 = [] := by rfl
lemma contrib_hExp_1_675 : contrib hExp (S6.mk 18 1 2 4 3 0) 1 = [] := by rfl
lemma contrib_hExp_1_676 : contrib hExp (S6.mk 18 2 1 2 0 5) 1 = [] := by rfl
lemma contrib_hExp_1_677 : contrib hExp (S6.mk 18 2 3 2 2 1) 1 = [] := by rfl
lemma contrib_hExp_1_678 : contrib hExp (S6.mk 18 3 0 0 3 4) 1 = [] := by rfl
lemma contrib_hExp_1_679 : contrib hExp (S6.mk 18 3 2 0 5 0) 1 = [] := by rfl
lemma contrib_hExp_1_680 : contrib hExp (S6.mk 18 3 4 0 1 2) 1 = [] := by rfl
lemma contrib_hExp_1_681 : contrib hExp (S6.mk 18 5 2 2 1 0) 1 = [] := by rfl
lemma contrib_hExp_1_682 : contrib hExp (S6.mk 18 6 3 0 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_683 : contrib hExp (S6.mk 19 0 0 1 0 8) 1 = [] := by rfl
lemma contrib_hExp_1_684 : contrib hExp (S6.mk 19 0 0 1 6 2) 1 = [] := by rfl
lemma contrib_hExp_1_685 : contrib hExp (S6.mk 19 0 0 7 0 2) 1 = [] := by rfl
lemma contrib_hExp_1_686 : contrib hExp (S6.mk 19 0 2 1 2 4) 1 = [] := by rfl
lemma contrib_hExp_1_687 : contrib hExp (S6.mk 19 0 4 1 4 0) 1 = [] := by rfl
lemma contrib_hExp_1_688 : contrib hExp (S6.mk 19 0 6 1 0 2) 1 = [(S6.mk 9 1 0 1 0 2, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_689 : contrib hExp (S6.mk 19 2 0 3 2 2) 1 = [] := by rfl
lemma contrib_hExp_1_690 : contrib hExp (S6.mk 19 2 4 3 0 0) 1 = [] := by rfl
lemma contrib_hExp_1_691 : contrib hExp (S6.mk 19 3 1 1 1 3) 1 = [] := by rfl
lemma contrib_hExp_1_692 : contrib hExp (S6.mk 19 6 0 1 0 2) 1 = [] := by rfl
lemma contrib_hExp_1_693 : contrib hExp (S6.mk 20 0 1 2 4 1) 1 = [] := by rfl
lemma contrib_hExp_1_694 : contrib hExp (S6.mk 20 0 3 2 0 3) 1 = [] := by rfl
lemma contrib_hExp_1_695 : contrib hExp (S6.mk 20 1 0 0 1 6) 1 = [] := by rfl
lemma contrib_hExp_1_696 : contrib hExp (S6.mk 20 1 0 0 7 0) 1 = [] := by rfl
lemma contrib_hExp_1_697 : contrib hExp (S6.mk 20 1 0 6 1 0) 1 = [] := by rfl
lemma contrib_hExp_1_698 : contrib hExp (S6.mk 20 1 2 0 3 2) 1 = [] := by rfl
lemma contrib_hExp_1_699 : contrib hExp (S6.mk 20 1 6 0 1 0) 1 = [(S6.mk 10 2 0 0 1 0, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_1_700 : contrib hExp (S6.mk 20 2 1 4 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_701 : contrib hExp (S6.mk 20 3 0 2 3 0) 1 = [] := by rfl
lemma contrib_hExp_1_702 : contrib hExp (S6.mk 20 4 1 0 2 1) 1 = [] := by rfl
lemma contrib_hExp_1_703 : contrib hExp (S6.mk 20 7 0 0 1 0) 1 = [] := by rfl
lemma contrib_hExp_1_704 : contrib hExp (S6.mk 21 0 0 3 0 4) 1 = [] := by rfl
lemma contrib_hExp_1_705 : contrib hExp (S6.mk 21 0 2 3 2 0) 1 = [] := by rfl
lemma contrib_hExp_1_706 : contrib hExp (S6.mk 21 1 3 1 1 1) 1 = [] := by rfl
lemma contrib_hExp_1_707 : contrib hExp (S6.mk 21 4 2 1 0 0) 1 = [] := by rfl
lemma contrib_hExp_1_708 : contrib hExp (S6.mk 22 1 0 2 1 2) 1 = [] := by rfl
lemma contrib_hExp_1_709 : contrib hExp (S6.mk 22 2 1 0 0 3) 1 = [] := by rfl
lemma contrib_hExp_1_710 : contrib hExp (S6.mk 23 0 0 5 0 0) 1 = [] := by rfl
lemma contrib_hExp_1_711 : contrib hExp (S6.mk 23 2 0 1 2 0) 1 = [] := by rfl
lemma contrib_hExp_1_712 : contrib hExp (S6.mk 24 0 3 0 0 1) 1 = [] := by rfl
lemma contrib_hExp_1_713 : contrib hExp (S6.mk 25 0 0 1 0 2) 1 = [] := by rfl
lemma contrib_hExp_1_714 : contrib hExp (S6.mk 26 1 0 0 1 0) 1 = [] := by rfl

lemma contrib_hExp_5_0 : contrib hExp (S6.mk 0 0 9 6 0 13) 5 = [] := by rfl
lemma contrib_hExp_5_1 : contrib hExp (S6.mk 0 0 9 6 6 7) 5 = [] := by rfl
lemma contrib_hExp_5_2 : contrib hExp (S6.mk 0 0 9 6 12 1) 5 = [] := by rfl
lemma contrib_hExp_5_3 : contrib hExp (S6.mk 0 0 9 12 0 7) 5 = [] := by rfl
lemma contrib_hExp_5_4 : contrib hExp (S6.mk 0 0 9 12 6 1) 5 = [] := by rfl
lemma contrib_hExp_5_5 : contrib hExp (S6.mk 0 0 9 18 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_6 : contrib hExp (S6.mk 0 0 11 6 8 3) 5 = [] := by rfl
lemma contrib_hExp_5_7 : contrib hExp (S6.mk 0 0 11 12 2 3) 5 = [] := by rfl
lemma contrib_hExp_5_8 : contrib hExp (S6.mk 0 0 15 6 0 7) 5 = [(S6.mk 0 0 3 4 0 6, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_9 : contrib hExp (S6.mk 0 0 15 6 6 1) 5 = [] := by rfl
lemma contrib_hExp_5_10 : contrib hExp (S6.mk 0 0 17 6 2 3) 5 = [(S6.mk 0 0 5 4 2 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_11 : contrib hExp (S6.mk 0 0 21 6 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_12 : contrib hExp (S6.mk 0 1 12 4 1 10) 5 = [(S6.mk 0 1 0 2 1 9, 9, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_13 : contrib hExp (S6.mk 0 1 14 4 3 6) 5 = [(S6.mk 0 1 2 2 3 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_14 : contrib hExp (S6.mk 0 1 16 4 5 2) 5 = [(S6.mk 0 1 4 2 5 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_15 : contrib hExp (S6.mk 0 1 18 4 1 4) 5 = [(S6.mk 0 1 6 2 1 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_16 : contrib hExp (S6.mk 0 2 11 2 4 9) 5 = [] := by rfl
lemma contrib_hExp_5_17 : contrib hExp (S6.mk 0 2 11 2 10 3) 5 = [] := by rfl
lemma contrib_hExp_5_18 : contrib hExp (S6.mk 0 2 11 8 4 3) 5 = [] := by rfl
lemma contrib_hExp_5_19 : contrib hExp (S6.mk 0 2 13 2 0 11) 5 = [(S6.mk 0 2 1 0 0 10, 10, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_20 : contrib hExp (S6.mk 0 2 15 2 2 7) 5 = [(S6.mk 0 2 3 0 2 6, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_21 : contrib hExp (S6.mk 0 2 17 2 4 3) 5 = [(S6.mk 0 2 5 0 4 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_22 : contrib hExp (S6.mk 0 2 19 2 0 5) 5 = [(S6.mk 0 2 7 0 0 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_23 : contrib hExp (S6.mk 0 3 10 6 1 8) 5 = [] := by rfl
lemma contrib_hExp_5_24 : contrib hExp (S6.mk 0 3 10 12 1 2) 5 = [] := by rfl
lemma contrib_hExp_5_25 : contrib hExp (S6.mk 0 3 12 6 3 4) 5 = [(S6.mk 0 3 0 4 3 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_26 : contrib hExp (S6.mk 0 3 16 6 1 2) 5 = [(S6.mk 0 3 4 4 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_27 : contrib hExp (S6.mk 0 4 11 4 6 3) 5 = [] := by rfl
lemma contrib_hExp_5_28 : contrib hExp (S6.mk 0 4 13 4 2 5) 5 = [(S6.mk 0 4 1 2 2 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_29 : contrib hExp (S6.mk 0 4 17 4 0 3) 5 = [(S6.mk 0 4 5 2 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_30 : contrib hExp (S6.mk 0 5 10 2 3 8) 5 = [] := by rfl
lemma contrib_hExp_5_31 : contrib hExp (S6.mk 0 5 12 2 5 4) 5 = [(S6.mk 0 5 0 0 5 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_32 : contrib hExp (S6.mk 0 5 14 2 1 6) 5 = [(S6.mk 0 5 2 0 1 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_33 : contrib hExp (S6.mk 0 5 16 2 3 2) 5 = [(S6.mk 0 5 4 0 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_34 : contrib hExp (S6.mk 0 6 9 6 0 7) 5 = [] := by rfl
lemma contrib_hExp_5_35 : contrib hExp (S6.mk 0 6 9 6 6 1) 5 = [] := by rfl
lemma contrib_hExp_5_36 : contrib hExp (S6.mk 0 6 9 12 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_37 : contrib hExp (S6.mk 0 6 11 6 2 3) 5 = [] := by rfl
lemma contrib_hExp_5_38 : contrib hExp (S6.mk 0 7 10 4 5 2) 5 = [] := by rfl
lemma contrib_hExp_5_39 : contrib hExp (S6.mk 0 7 12 4 1 4) 5 = [(S6.mk 0 7 0 2 1 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_40 : contrib hExp (S6.mk 0 8 11 2 4 3) 5 = [] := by rfl
lemma contrib_hExp_5_41 : contrib hExp (S6.mk 0 8 13 2 0 5) 5 = [(S6.mk 0 8 1 0 0 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_42 : contrib hExp (S6.mk 0 12 9 6 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_43 : contrib hExp (S6.mk 1 0 12 7 0 8) 5 = [(S6.mk 1 0 0 5 0 7, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_44 : contrib hExp (S6.mk 1 0 12 7 6 2) 5 = [(S6.mk 1 0 0 5 6 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_45 : contrib hExp (S6.mk 1 0 14 7 2 4) 5 = [(S6.mk 1 0 2 5 2 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_46 : contrib hExp (S6.mk 1 0 18 7 0 2) 5 = [(S6.mk 1 0 6 5 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_47 : contrib hExp (S6.mk 1 1 13 5 5 3) 5 = [(S6.mk 1 1 1 3 5 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_48 : contrib hExp (S6.mk 1 1 15 5 1 5) 5 = [(S6.mk 1 1 3 3 1 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_49 : contrib hExp (S6.mk 1 2 12 3 2 8) 5 = [(S6.mk 1 2 0 1 2 7, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_50 : contrib hExp (S6.mk 1 2 12 9 2 2) 5 = [(S6.mk 1 2 0 7 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_51 : contrib hExp (S6.mk 1 2 14 3 4 4) 5 = [(S6.mk 1 2 2 1 4 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_52 : contrib hExp (S6.mk 1 2 18 3 2 2) 5 = [(S6.mk 1 2 6 1 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_53 : contrib hExp (S6.mk 1 3 7 1 7 9) 5 = [] := by rfl
lemma contrib_hExp_5_54 : contrib hExp (S6.mk 1 3 7 1 13 3) 5 = [] := by rfl
lemma contrib_hExp_5_55 : contrib hExp (S6.mk 1 3 7 7 7 3) 5 = [] := by rfl
lemma contrib_hExp_5_56 : contrib hExp (S6.mk 1 3 9 1 3 11) 5 = [] := by rfl
lemma contrib_hExp_5_57 : contrib hExp (S6.mk 1 3 9 1 9 5) 5 = [] := by rfl
lemma contrib_hExp_5_58 : contrib hExp (S6.mk 1 3 9 7 3 5) 5 = [] := by rfl
lemma contrib_hExp_5_59 : contrib hExp (S6.mk 1 3 11 1 5 7) 5 = [] := by rfl
lemma contrib_hExp_5_60 : contrib hExp (S6.mk 1 3 11 1 11 1) 5 = [] := by rfl
lemma contrib_hExp_5_61 : contrib hExp (S6.mk 1 3 11 7 5 1) 5 = [] := by rfl
lemma contrib_hExp_5_62 : contrib hExp (S6.mk 1 3 13 1 1 9) 5 = [] := by rfl
lemma contrib_hExp_5_63 : contrib hExp (S6.mk 1 3 13 1 7 3) 5 = [] := by rfl
lemma contrib_hExp_5_64 : contrib hExp (S6.mk 1 3 13 7 1 3) 5 = [(S6.mk 1 3 1 5 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_65 : contrib hExp (S6.mk 1 3 15 1 3 5) 5 = [] := by rfl
lemma contrib_hExp_5_66 : contrib hExp (S6.mk 1 3 17 1 5 1) 5 = [] := by rfl
lemma contrib_hExp_5_67 : contrib hExp (S6.mk 1 4 8 5 6 4) 5 = [] := by rfl
lemma contrib_hExp_5_68 : contrib hExp (S6.mk 1 4 10 5 2 6) 5 = [] := by rfl
lemma contrib_hExp_5_69 : contrib hExp (S6.mk 1 4 12 5 4 2) 5 = [(S6.mk 1 4 0 3 4 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_70 : contrib hExp (S6.mk 1 5 7 3 3 9) 5 = [] := by rfl
lemma contrib_hExp_5_71 : contrib hExp (S6.mk 1 5 7 3 9 3) 5 = [] := by rfl
lemma contrib_hExp_5_72 : contrib hExp (S6.mk 1 5 7 9 3 3) 5 = [] := by rfl
lemma contrib_hExp_5_73 : contrib hExp (S6.mk 1 5 9 3 5 5) 5 = [] := by rfl
lemma contrib_hExp_5_74 : contrib hExp (S6.mk 1 5 11 3 1 7) 5 = [] := by rfl
lemma contrib_hExp_5_75 : contrib hExp (S6.mk 1 5 11 3 7 1) 5 = [] := by rfl
lemma contrib_hExp_5_76 : contrib hExp (S6.mk 1 5 11 9 1 1) 5 = [] := by rfl
lemma contrib_hExp_5_77 : contrib hExp (S6.mk 1 5 13 3 3 3) 5 = [(S6.mk 1 5 1 1 3 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_78 : contrib hExp (S6.mk 1 5 17 3 1 1) 5 = [] := by rfl
lemma contrib_hExp_5_79 : contrib hExp (S6.mk 1 6 6 1 6 8) 5 = [] := by rfl
lemma contrib_hExp_5_80 : contrib hExp (S6.mk 1 6 6 1 12 2) 5 = [] := by rfl
lemma contrib_hExp_5_81 : contrib hExp (S6.mk 1 6 6 7 6 2) 5 = [] := by rfl
lemma contrib_hExp_5_82 : contrib hExp (S6.mk 1 6 8 1 2 10) 5 = [] := by rfl
lemma contrib_hExp_5_83 : contrib hExp (S6.mk 1 6 8 1 8 4) 5 = [] := by rfl
lemma contrib_hExp_5_84 : contrib hExp (S6.mk 1 6 8 7 2 4) 5 = [] := by rfl
lemma contrib_hExp_5_85 : contrib hExp (S6.mk 1 6 10 1 4 6) 5 = [] := by rfl
lemma contrib_hExp_5_86 : contrib hExp (S6.mk 1 6 10 1 10 0) 5 = [] := by rfl
lemma contrib_hExp_5_87 : contrib hExp (S6.mk 1 6 10 7 4 0) 5 = [] := by rfl
lemma contrib_hExp_5_88 : contrib hExp (S6.mk 1 6 12 1 6 2) 5 = [] := by rfl
lemma contrib_hExp_5_89 : contrib hExp (S6.mk 1 6 14 1 2 4) 5 = [] := by rfl
lemma contrib_hExp_5_90 : contrib hExp (S6.mk 1 7 7 5 5 3) 5 = [] := by rfl
lemma contrib_hExp_5_91 : contrib hExp (S6.mk 1 7 9 5 1 5) 5 = [] := by rfl
lemma contrib_hExp_5_92 : contrib hExp (S6.mk 1 7 11 5 3 1) 5 = [] := by rfl
lemma contrib_hExp_5_93 : contrib hExp (S6.mk 1 8 6 3 2 8) 5 = [] := by rfl
lemma contrib_hExp_5_94 : contrib hExp (S6.mk 1 8 6 3 8 2) 5 = [] := by rfl
lemma contrib_hExp_5_95 : contrib hExp (S6.mk 1 8 6 9 2 2) 5 = [] := by rfl
lemma contrib_hExp_5_96 : contrib hExp (S6.mk 1 8 8 3 4 4) 5 = [] := by rfl
lemma contrib_hExp_5_97 : contrib hExp (S6.mk 1 8 10 3 6 0) 5 = [] := by rfl
lemma contrib_hExp_5_98 : contrib hExp (S6.mk 1 8 12 3 2 2) 5 = [(S6.mk 1 8 0 1 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_99 : contrib hExp (S6.mk 1 9 7 1 1 9) 5 = [] := by rfl
lemma contrib_hExp_5_100 : contrib hExp (S6.mk 1 9 9 1 3 5) 5 = [] := by rfl
lemma contrib_hExp_5_101 : contrib hExp (S6.mk 1 9 11 1 5 1) 5 = [] := by rfl
lemma contrib_hExp_5_102 : contrib hExp (S6.mk 1 9 13 1 1 3) 5 = [] := by rfl
lemma contrib_hExp_5_103 : contrib hExp (S6.mk 1 10 6 5 4 2) 5 = [] := by rfl
lemma contrib_hExp_5_104 : contrib hExp (S6.mk 1 10 10 5 2 0) 5 = [] := by rfl
lemma contrib_hExp_5_105 : contrib hExp (S6.mk 1 11 7 3 3 3) 5 = [] := by rfl
lemma contrib_hExp_5_106 : contrib hExp (S6.mk 1 11 11 3 1 1) 5 = [] := by rfl
lemma contrib_hExp_5_107 : contrib hExp (S6.mk 1 12 8 1 2 4) 5 = [] := by rfl
lemma contrib_hExp_5_108 : contrib hExp (S6.mk 1 14 6 3 2 2) 5 = [] := by rfl
lemma contrib_hExp_5_109 : contrib hExp (S6.mk 2 0 9 2 6 9) 5 = [] := by rfl
lemma contrib_hExp_5_110 : contrib hExp (S6.mk 2 0 9 8 6 3) 5 = [] := by rfl
lemma contrib_hExp_5_111 : contrib hExp (S6.mk 2 0 11 2 2 11) 5 = [] := by rfl
lemma contrib_hExp_5_112 : contrib hExp (S6.mk 2 0 11 8 2 5) 5 = [] := by rfl
lemma contrib_hExp_5_113 : contrib hExp (S6.mk 2 0 13 2 4 7) 5 = [(S6.mk 2 0 1 0 4 6, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_114 : contrib hExp (S6.mk 2 0 13 2 10 1) 5 = [] := by rfl
lemma contrib_hExp_5_115 : contrib hExp (S6.mk 2 0 15 2 6 3) 5 = [(S6.mk 2 0 3 0 6 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_116 : contrib hExp (S6.mk 2 0 17 2 2 5) 5 = [(S6.mk 2 0 5 0 2 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_117 : contrib hExp (S6.mk 2 1 12 6 1 6) 5 = [(S6.mk 0 0 3 4 0 6, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 3 4 0 6, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 0 4 1 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_118 : contrib hExp (S6.mk 2 1 14 6 3 2) 5 = [(S6.mk 0 0 5 4 2 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 5 4 2 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 2 4 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_119 : contrib hExp (S6.mk 2 2 9 4 2 9) 5 = [(S6.mk 0 1 0 2 1 9, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 2 1 9, 9, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_120 : contrib hExp (S6.mk 2 2 9 4 8 3) 5 = [(S6.mk 0 1 0 2 7 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 2 7 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_121 : contrib hExp (S6.mk 2 2 9 10 2 3) 5 = [(S6.mk 0 1 0 8 1 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 8 1 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_122 : contrib hExp (S6.mk 2 2 11 4 4 5) 5 = [(S6.mk 0 1 2 2 3 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 2 2 3 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_123 : contrib hExp (S6.mk 2 2 13 4 6 1) 5 = [(S6.mk 0 1 4 2 5 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 4 2 5 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_124 : contrib hExp (S6.mk 2 2 15 4 2 3) 5 = [(S6.mk 0 1 6 2 1 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 6 2 1 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 3 2 2 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_125 : contrib hExp (S6.mk 2 3 8 2 5 8) 5 = [] := by rfl
lemma contrib_hExp_5_126 : contrib hExp (S6.mk 2 3 8 2 11 2) 5 = [] := by rfl
lemma contrib_hExp_5_127 : contrib hExp (S6.mk 2 3 8 8 5 2) 5 = [] := by rfl
lemma contrib_hExp_5_128 : contrib hExp (S6.mk 2 3 10 2 1 10) 5 = [(S6.mk 0 2 1 0 0 10, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 1 0 0 10, 10, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_129 : contrib hExp (S6.mk 2 3 10 2 7 4) 5 = [(S6.mk 0 2 1 0 6 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 1 0 6 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_130 : contrib hExp (S6.mk 2 3 12 2 3 6) 5 = [(S6.mk 0 2 3 0 2 6, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 3 0 2 6, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 0 0 3 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_131 : contrib hExp (S6.mk 2 3 14 2 5 2) 5 = [(S6.mk 0 2 5 0 4 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 5 0 4 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 2 0 5 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_132 : contrib hExp (S6.mk 2 3 16 2 1 4) 5 = [(S6.mk 0 2 7 0 0 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 7 0 0 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 4 0 1 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_133 : contrib hExp (S6.mk 2 4 7 6 2 7) 5 = [] := by rfl
lemma contrib_hExp_5_134 : contrib hExp (S6.mk 2 4 7 6 8 1) 5 = [] := by rfl
lemma contrib_hExp_5_135 : contrib hExp (S6.mk 2 4 9 6 4 3) 5 = [(S6.mk 0 3 0 4 3 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 0 4 3 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_136 : contrib hExp (S6.mk 2 4 13 6 2 1) 5 = [(S6.mk 0 3 4 4 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 4 4 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_137 : contrib hExp (S6.mk 2 5 8 4 7 2) 5 = [] := by rfl
lemma contrib_hExp_5_138 : contrib hExp (S6.mk 2 5 14 4 1 2) 5 = [(S6.mk 0 4 5 2 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 5 2 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 5 2 2 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_139 : contrib hExp (S6.mk 2 6 7 2 10 1) 5 = [] := by rfl
lemma contrib_hExp_5_140 : contrib hExp (S6.mk 2 6 7 8 4 1) 5 = [] := by rfl
lemma contrib_hExp_5_141 : contrib hExp (S6.mk 2 6 9 2 6 3) 5 = [(S6.mk 0 5 0 0 5 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 0 0 5 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_142 : contrib hExp (S6.mk 2 6 11 2 2 5) 5 = [(S6.mk 0 5 2 0 1 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 2 0 1 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_143 : contrib hExp (S6.mk 2 6 13 2 4 1) 5 = [(S6.mk 0 5 4 0 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 4 0 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_144 : contrib hExp (S6.mk 2 7 6 6 1 6) 5 = [] := by rfl
lemma contrib_hExp_5_145 : contrib hExp (S6.mk 2 7 6 6 7 0) 5 = [] := by rfl
lemma contrib_hExp_5_146 : contrib hExp (S6.mk 2 7 6 12 1 0) 5 = [] := by rfl
lemma contrib_hExp_5_147 : contrib hExp (S6.mk 2 7 8 6 3 2) 5 = [] := by rfl
lemma contrib_hExp_5_148 : contrib hExp (S6.mk 2 9 6 2 3 6) 5 = [] := by rfl
lemma contrib_hExp_5_149 : contrib hExp (S6.mk 2 9 6 2 9 0) 5 = [] := by rfl
lemma contrib_hExp_5_150 : contrib hExp (S6.mk 2 9 6 8 3 0) 5 = [] := by rfl
lemma contrib_hExp_5_151 : contrib hExp (S6.mk 2 9 8 2 5 2) 5 = [] := by rfl
lemma contrib_hExp_5_152 : contrib hExp (S6.mk 2 9 12 2 3 0) 5 = [] := by rfl
lemma contrib_hExp_5_153 : contrib hExp (S6.mk 2 10 7 6 2 1) 5 = [] := by rfl
lemma contrib_hExp_5_154 : contrib hExp (S6.mk 2 11 6 4 5 0) 5 = [] := by rfl
lemma contrib_hExp_5_155 : contrib hExp (S6.mk 2 11 8 4 1 2) 5 = [] := by rfl
lemma contrib_hExp_5_156 : contrib hExp (S6.mk 2 12 7 2 4 1) 5 = [] := by rfl
lemma contrib_hExp_5_157 : contrib hExp (S6.mk 2 15 6 2 3 0) 5 = [] := by rfl
lemma contrib_hExp_5_158 : contrib hExp (S6.mk 3 0 12 3 6 4) 5 = [(S6.mk 3 0 0 1 6 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_159 : contrib hExp (S6.mk 3 1 9 1 1 13) 5 = [] := by rfl
lemma contrib_hExp_5_160 : contrib hExp (S6.mk 3 1 9 1 7 7) 5 = [] := by rfl
lemma contrib_hExp_5_161 : contrib hExp (S6.mk 3 1 9 1 13 1) 5 = [] := by rfl
lemma contrib_hExp_5_162 : contrib hExp (S6.mk 3 1 9 7 1 7) 5 = [(S6.mk 1 0 0 5 0 7, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 5 0 7, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_163 : contrib hExp (S6.mk 3 1 9 7 7 1) 5 = [(S6.mk 1 0 0 5 6 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 5 6 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_164 : contrib hExp (S6.mk 3 1 9 13 1 1) 5 = [(S6.mk 1 0 0 11 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 11 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_165 : contrib hExp (S6.mk 3 1 15 1 7 1) 5 = [] := by rfl
lemma contrib_hExp_5_166 : contrib hExp (S6.mk 3 3 11 3 5 3) 5 = [(S6.mk 1 2 2 1 4 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 2 1 4 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_167 : contrib hExp (S6.mk 3 3 15 3 3 1) 5 = [(S6.mk 1 2 6 1 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 6 1 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_168 : contrib hExp (S6.mk 4 0 9 4 6 5) 5 = [] := by rfl
lemma contrib_hExp_5_169 : contrib hExp (S6.mk 4 0 11 4 2 7) 5 = [] := by rfl
lemma contrib_hExp_5_170 : contrib hExp (S6.mk 4 0 11 4 8 1) 5 = [] := by rfl
lemma contrib_hExp_5_171 : contrib hExp (S6.mk 4 0 11 10 2 1) 5 = [] := by rfl
lemma contrib_hExp_5_172 : contrib hExp (S6.mk 4 0 17 4 2 1) 5 = [] := by rfl
lemma contrib_hExp_5_173 : contrib hExp (S6.mk 4 1 6 2 7 8) 5 = [] := by rfl
lemma contrib_hExp_5_174 : contrib hExp (S6.mk 4 1 6 2 13 2) 5 = [] := by rfl
lemma contrib_hExp_5_175 : contrib hExp (S6.mk 4 1 6 8 7 2) 5 = [] := by rfl
lemma contrib_hExp_5_176 : contrib hExp (S6.mk 4 1 8 2 3 10) 5 = [] := by rfl
lemma contrib_hExp_5_177 : contrib hExp (S6.mk 4 1 8 2 9 4) 5 = [] := by rfl
lemma contrib_hExp_5_178 : contrib hExp (S6.mk 4 1 8 8 3 4) 5 = [] := by rfl
lemma contrib_hExp_5_179 : contrib hExp (S6.mk 4 1 10 2 5 6) 5 = [(S6.mk 2 0 1 0 4 6, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 1 0 4 6, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_180 : contrib hExp (S6.mk 4 1 10 2 11 0) 5 = [] := by rfl
lemma contrib_hExp_5_181 : contrib hExp (S6.mk 4 1 10 8 5 0) 5 = [] := by rfl
lemma contrib_hExp_5_182 : contrib hExp (S6.mk 4 1 12 2 7 2) 5 = [(S6.mk 2 0 3 0 6 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 3 0 6 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 0 7 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_183 : contrib hExp (S6.mk 4 1 14 2 3 4) 5 = [(S6.mk 2 0 5 0 2 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 5 0 2 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 2 0 3 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_184 : contrib hExp (S6.mk 4 1 16 2 5 0) 5 = [] := by rfl
lemma contrib_hExp_5_185 : contrib hExp (S6.mk 4 1 18 2 1 2) 5 = [(S6.mk 2 0 9 0 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 9 0 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 6 0 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_186 : contrib hExp (S6.mk 4 2 7 0 6 9) 5 = [] := by rfl
lemma contrib_hExp_5_187 : contrib hExp (S6.mk 4 2 7 0 12 3) 5 = [] := by rfl
lemma contrib_hExp_5_188 : contrib hExp (S6.mk 4 2 7 6 6 3) 5 = [(S6.mk 0 0 1 4 4 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_189 : contrib hExp (S6.mk 4 2 9 0 2 11) 5 = [] := by rfl
lemma contrib_hExp_5_190 : contrib hExp (S6.mk 4 2 9 0 8 5) 5 = [] := by rfl
lemma contrib_hExp_5_191 : contrib hExp (S6.mk 4 2 9 6 2 5) 5 = [(S6.mk 0 0 3 4 0 6, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 0 4 1 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 0 4 1 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_192 : contrib hExp (S6.mk 4 2 11 0 4 7) 5 = [] := by rfl
lemma contrib_hExp_5_193 : contrib hExp (S6.mk 4 2 11 0 10 1) 5 = [] := by rfl
lemma contrib_hExp_5_194 : contrib hExp (S6.mk 4 2 11 6 4 1) 5 = [(S6.mk 0 0 5 4 2 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 2 4 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 2 4 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_195 : contrib hExp (S6.mk 4 2 13 0 6 3) 5 = [] := by rfl
lemma contrib_hExp_5_196 : contrib hExp (S6.mk 4 2 15 0 2 5) 5 = [] := by rfl
lemma contrib_hExp_5_197 : contrib hExp (S6.mk 4 2 17 0 4 1) 5 = [] := by rfl
lemma contrib_hExp_5_198 : contrib hExp (S6.mk 4 3 6 4 3 8) 5 = [(S6.mk 0 1 0 2 1 9, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_199 : contrib hExp (S6.mk 4 3 6 4 9 2) 5 = [(S6.mk 0 1 0 2 7 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_200 : contrib hExp (S6.mk 4 3 6 10 3 2) 5 = [(S6.mk 0 1 0 8 1 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_201 : contrib hExp (S6.mk 4 3 8 4 5 4) 5 = [(S6.mk 0 1 2 2 3 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_202 : contrib hExp (S6.mk 4 3 10 4 7 0) 5 = [(S6.mk 0 1 4 2 5 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_203 : contrib hExp (S6.mk 4 3 12 4 3 2) 5 = [(S6.mk 0 1 6 2 1 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 3 2 2 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 3 2 2 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 3 0 2 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_204 : contrib hExp (S6.mk 4 4 7 2 2 9) 5 = [(S6.mk 0 2 1 0 0 10, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_205 : contrib hExp (S6.mk 4 4 7 2 8 3) 5 = [(S6.mk 0 2 1 0 6 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_206 : contrib hExp (S6.mk 4 4 7 8 2 3) 5 = [(S6.mk 0 2 1 6 0 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_207 : contrib hExp (S6.mk 4 4 9 2 4 5) 5 = [(S6.mk 0 2 3 0 2 6, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 0 0 3 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 0 0 3 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_208 : contrib hExp (S6.mk 4 4 11 2 6 1) 5 = [(S6.mk 0 2 5 0 4 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 2 0 5 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 2 0 5 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_209 : contrib hExp (S6.mk 4 4 13 2 2 3) 5 = [(S6.mk 0 2 7 0 0 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 4 0 1 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 4 0 1 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 4 1 0 2 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_210 : contrib hExp (S6.mk 4 5 6 0 5 8) 5 = [] := by rfl
lemma contrib_hExp_5_211 : contrib hExp (S6.mk 4 5 6 0 11 2) 5 = [] := by rfl
lemma contrib_hExp_5_212 : contrib hExp (S6.mk 4 5 6 6 5 2) 5 = [(S6.mk 0 3 0 4 3 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_213 : contrib hExp (S6.mk 4 5 8 0 1 10) 5 = [] := by rfl
lemma contrib_hExp_5_214 : contrib hExp (S6.mk 4 5 8 0 7 4) 5 = [] := by rfl
lemma contrib_hExp_5_215 : contrib hExp (S6.mk 4 5 8 6 1 4) 5 = [] := by rfl
lemma contrib_hExp_5_216 : contrib hExp (S6.mk 4 5 10 0 3 6) 5 = [] := by rfl
lemma contrib_hExp_5_217 : contrib hExp (S6.mk 4 5 10 0 9 0) 5 = [] := by rfl
lemma contrib_hExp_5_218 : contrib hExp (S6.mk 4 5 10 6 3 0) 5 = [(S6.mk 0 3 4 4 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_219 : contrib hExp (S6.mk 4 5 12 0 5 2) 5 = [] := by rfl
lemma contrib_hExp_5_220 : contrib hExp (S6.mk 4 5 14 0 1 4) 5 = [] := by rfl
lemma contrib_hExp_5_221 : contrib hExp (S6.mk 4 5 16 0 3 0) 5 = [] := by rfl
lemma contrib_hExp_5_222 : contrib hExp (S6.mk 4 6 7 4 4 3) 5 = [(S6.mk 0 4 1 2 2 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_223 : contrib hExp (S6.mk 4 6 9 4 0 5) 5 = [] := by rfl
lemma contrib_hExp_5_224 : contrib hExp (S6.mk 4 6 11 4 2 1) 5 = [(S6.mk 0 4 5 2 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 5 2 2 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 5 2 2 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_225 : contrib hExp (S6.mk 4 7 6 2 1 8) 5 = [] := by rfl
lemma contrib_hExp_5_226 : contrib hExp (S6.mk 4 7 6 2 7 2) 5 = [(S6.mk 0 5 0 0 5 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_227 : contrib hExp (S6.mk 4 7 6 8 1 2) 5 = [] := by rfl
lemma contrib_hExp_5_228 : contrib hExp (S6.mk 4 7 8 2 3 4) 5 = [(S6.mk 0 5 2 0 1 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_229 : contrib hExp (S6.mk 4 7 10 2 5 0) 5 = [(S6.mk 0 5 4 0 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_230 : contrib hExp (S6.mk 4 7 12 2 1 2) 5 = [(S6.mk 2 6 3 0 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 6 3 0 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 7 0 0 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_231 : contrib hExp (S6.mk 4 8 7 0 6 3) 5 = [] := by rfl
lemma contrib_hExp_5_232 : contrib hExp (S6.mk 4 8 7 6 0 3) 5 = [] := by rfl
lemma contrib_hExp_5_233 : contrib hExp (S6.mk 4 8 9 0 2 5) 5 = [] := by rfl
lemma contrib_hExp_5_234 : contrib hExp (S6.mk 4 8 11 0 4 1) 5 = [] := by rfl
lemma contrib_hExp_5_235 : contrib hExp (S6.mk 4 8 13 0 0 3) 5 = [] := by rfl
lemma contrib_hExp_5_236 : contrib hExp (S6.mk 4 9 6 4 3 2) 5 = [(S6.mk 0 7 0 2 1 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_237 : contrib hExp (S6.mk 4 9 10 4 1 0) 5 = [] := by rfl
lemma contrib_hExp_5_238 : contrib hExp (S6.mk 4 10 7 2 2 3) 5 = [(S6.mk 0 8 1 0 0 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_239 : contrib hExp (S6.mk 4 10 11 2 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_240 : contrib hExp (S6.mk 4 11 6 0 5 2) 5 = [] := by rfl
lemma contrib_hExp_5_241 : contrib hExp (S6.mk 4 11 8 0 1 4) 5 = [] := by rfl
lemma contrib_hExp_5_242 : contrib hExp (S6.mk 4 11 10 0 3 0) 5 = [] := by rfl
lemma contrib_hExp_5_243 : contrib hExp (S6.mk 4 13 6 2 1 2) 5 = [] := by rfl
lemma contrib_hExp_5_244 : contrib hExp (S6.mk 4 14 7 0 0 3) 5 = [] := by rfl
lemma contrib_hExp_5_245 : contrib hExp (S6.mk 5 0 10 5 4 4) 5 = [(S6.mk 0 0 1 4 4 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 1 4 4 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_246 : contrib hExp (S6.mk 5 0 12 5 0 6) 5 = [(S6.mk 0 0 3 4 0 6, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 3 4 0 6, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 0 3 0 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_247 : contrib hExp (S6.mk 5 0 14 5 2 2) 5 = [(S6.mk 0 0 5 4 2 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 5 4 2 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 2 3 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_248 : contrib hExp (S6.mk 5 1 7 3 5 7) 5 = [] := by rfl
lemma contrib_hExp_5_249 : contrib hExp (S6.mk 5 1 7 3 11 1) 5 = [] := by rfl
lemma contrib_hExp_5_250 : contrib hExp (S6.mk 5 1 7 9 5 1) 5 = [] := by rfl
lemma contrib_hExp_5_251 : contrib hExp (S6.mk 5 1 9 3 1 9) 5 = [(S6.mk 0 1 0 2 1 9, 9, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 1 0 9, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 2 1 9, 9, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 1 0 9, 9, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_252 : contrib hExp (S6.mk 5 1 9 3 7 3) 5 = [(S6.mk 0 1 0 2 7 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 1 6 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 2 7 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 1 6 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_253 : contrib hExp (S6.mk 5 1 9 9 1 3) 5 = [(S6.mk 0 1 0 8 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 7 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 8 1 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 7 0 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_254 : contrib hExp (S6.mk 5 1 11 3 3 5) 5 = [(S6.mk 0 1 2 2 3 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 2 1 2 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 2 2 3 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 2 1 2 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_255 : contrib hExp (S6.mk 5 1 13 3 5 1) 5 = [(S6.mk 0 1 4 2 5 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 4 1 4 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 4 2 5 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 4 1 4 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_256 : contrib hExp (S6.mk 5 1 15 3 1 3) 5 = [(S6.mk 0 1 6 2 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 6 1 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 6 2 1 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 6 1 0 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 3 1 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_257 : contrib hExp (S6.mk 5 2 6 7 2 6) 5 = [(S6.mk 1 0 0 5 0 7, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_258 : contrib hExp (S6.mk 5 2 6 13 2 0) 5 = [(S6.mk 1 0 0 11 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_259 : contrib hExp (S6.mk 5 2 8 1 4 8) 5 = [] := by rfl
lemma contrib_hExp_5_260 : contrib hExp (S6.mk 5 2 8 1 10 2) 5 = [] := by rfl
lemma contrib_hExp_5_261 : contrib hExp (S6.mk 5 2 8 7 4 2) 5 = [(S6.mk 1 0 2 5 2 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_262 : contrib hExp (S6.mk 5 2 10 1 0 10) 5 = [(S6.mk 0 2 1 0 0 10, 10, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 1 0 0 10, 10, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_263 : contrib hExp (S6.mk 5 2 10 1 6 4) 5 = [(S6.mk 0 2 1 0 6 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 1 0 6 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_264 : contrib hExp (S6.mk 5 2 10 7 0 4) 5 = [(S6.mk 0 2 1 6 0 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 1 6 0 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_265 : contrib hExp (S6.mk 5 2 12 1 2 6) 5 = [(S6.mk 0 2 3 0 2 6, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 3 0 2 6, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_266 : contrib hExp (S6.mk 5 2 12 7 2 0) 5 = [(S6.mk 1 0 6 5 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_267 : contrib hExp (S6.mk 5 2 14 1 4 2) 5 = [(S6.mk 0 2 5 0 4 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 5 0 4 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_268 : contrib hExp (S6.mk 5 2 16 1 0 4) 5 = [(S6.mk 0 2 7 0 0 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 7 0 0 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_269 : contrib hExp (S6.mk 5 3 7 5 1 7) 5 = [] := by rfl
lemma contrib_hExp_5_270 : contrib hExp (S6.mk 5 3 7 5 7 1) 5 = [(S6.mk 1 1 1 3 5 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_271 : contrib hExp (S6.mk 5 3 7 11 1 1) 5 = [] := by rfl
lemma contrib_hExp_5_272 : contrib hExp (S6.mk 5 3 9 5 3 3) 5 = [(S6.mk 0 3 0 4 3 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 3 3 1 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 0 3 2 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 0 4 3 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 0 3 2 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_273 : contrib hExp (S6.mk 5 3 13 5 1 1) 5 = [(S6.mk 0 3 4 4 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 4 3 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 4 4 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 4 3 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_274 : contrib hExp (S6.mk 5 4 6 3 4 6) 5 = [(S6.mk 1 2 0 1 2 7, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_275 : contrib hExp (S6.mk 5 4 6 3 10 0) 5 = [(S6.mk 1 2 0 1 8 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_276 : contrib hExp (S6.mk 5 4 6 9 4 0) 5 = [(S6.mk 1 2 0 7 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_277 : contrib hExp (S6.mk 5 4 8 3 6 2) 5 = [(S6.mk 1 2 2 1 4 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_278 : contrib hExp (S6.mk 5 4 10 3 2 4) 5 = [(S6.mk 0 4 1 2 2 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 4 1 0 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 1 1 1 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 1 2 2 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 1 1 1 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_279 : contrib hExp (S6.mk 5 4 12 3 4 0) 5 = [(S6.mk 1 2 6 1 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_280 : contrib hExp (S6.mk 5 4 14 3 0 2) 5 = [(S6.mk 0 4 5 2 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 5 2 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 2 1 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_281 : contrib hExp (S6.mk 5 5 7 1 3 7) 5 = [] := by rfl
lemma contrib_hExp_5_282 : contrib hExp (S6.mk 5 5 7 1 9 1) 5 = [] := by rfl
lemma contrib_hExp_5_283 : contrib hExp (S6.mk 5 5 7 7 3 1) 5 = [(S6.mk 1 3 1 5 1 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_284 : contrib hExp (S6.mk 5 5 9 1 5 3) 5 = [(S6.mk 0 5 0 0 5 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 0 0 5 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_285 : contrib hExp (S6.mk 5 5 11 1 1 5) 5 = [(S6.mk 0 5 2 0 1 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 2 0 1 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_286 : contrib hExp (S6.mk 5 5 13 1 3 1) 5 = [(S6.mk 0 5 4 0 3 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 4 0 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_287 : contrib hExp (S6.mk 5 6 6 5 0 6) 5 = [] := by rfl
lemma contrib_hExp_5_288 : contrib hExp (S6.mk 5 6 6 5 6 0) 5 = [(S6.mk 1 4 0 3 4 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_289 : contrib hExp (S6.mk 5 6 8 5 2 2) 5 = [(S6.mk 1 4 2 3 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_290 : contrib hExp (S6.mk 5 6 12 5 0 0) 5 = [] := by rfl
lemma contrib_hExp_5_291 : contrib hExp (S6.mk 5 7 7 3 5 1) 5 = [(S6.mk 1 5 1 1 3 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_292 : contrib hExp (S6.mk 5 7 9 3 1 3) 5 = [(S6.mk 0 7 0 2 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 6 0 1 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 7 0 2 1 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 6 0 1 0 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_293 : contrib hExp (S6.mk 5 8 6 1 2 6) 5 = [] := by rfl
lemma contrib_hExp_5_294 : contrib hExp (S6.mk 5 8 6 1 8 0) 5 = [] := by rfl
lemma contrib_hExp_5_295 : contrib hExp (S6.mk 5 8 6 7 2 0) 5 = [(S6.mk 1 6 0 5 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_296 : contrib hExp (S6.mk 5 8 8 1 4 2) 5 = [] := by rfl
lemma contrib_hExp_5_297 : contrib hExp (S6.mk 5 8 12 1 2 0) 5 = [] := by rfl
lemma contrib_hExp_5_298 : contrib hExp (S6.mk 5 9 7 5 1 1) 5 = [] := by rfl
lemma contrib_hExp_5_299 : contrib hExp (S6.mk 5 10 6 3 4 0) 5 = [(S6.mk 1 8 0 1 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_300 : contrib hExp (S6.mk 5 10 8 3 0 2) 5 = [] := by rfl
lemma contrib_hExp_5_301 : contrib hExp (S6.mk 5 11 7 1 3 1) 5 = [] := by rfl
lemma contrib_hExp_5_302 : contrib hExp (S6.mk 5 14 6 1 2 0) 5 = [] := by rfl
lemma contrib_hExp_5_303 : contrib hExp (S6.mk 6 0 7 0 4 11) 5 = [] := by rfl
lemma contrib_hExp_5_304 : contrib hExp (S6.mk 6 0 7 0 10 5) 5 = [] := by rfl
lemma contrib_hExp_5_305 : contrib hExp (S6.mk 6 0 7 6 4 5) 5 = [] := by rfl
lemma contrib_hExp_5_306 : contrib hExp (S6.mk 6 0 9 0 0 13) 5 = [] := by rfl
lemma contrib_hExp_5_307 : contrib hExp (S6.mk 6 0 9 0 6 7) 5 = [] := by rfl
lemma contrib_hExp_5_308 : contrib hExp (S6.mk 6 0 9 0 12 1) 5 = [] := by rfl
lemma contrib_hExp_5_309 : contrib hExp (S6.mk 6 0 9 6 0 7) 5 = [(S6.mk 1 0 0 5 0 7, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 5 0 7, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_310 : contrib hExp (S6.mk 6 0 9 6 6 1) 5 = [(S6.mk 1 0 0 5 6 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 5 6 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_311 : contrib hExp (S6.mk 6 0 9 12 0 1) 5 = [(S6.mk 1 0 0 11 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 11 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_312 : contrib hExp (S6.mk 6 0 11 0 2 9) 5 = [] := by rfl
lemma contrib_hExp_5_313 : contrib hExp (S6.mk 6 0 11 0 8 3) 5 = [] := by rfl
lemma contrib_hExp_5_314 : contrib hExp (S6.mk 6 0 11 6 2 3) 5 = [(S6.mk 1 0 2 5 2 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 2 5 2 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_315 : contrib hExp (S6.mk 6 0 13 0 4 5) 5 = [] := by rfl
lemma contrib_hExp_5_316 : contrib hExp (S6.mk 6 0 15 0 0 7) 5 = [] := by rfl
lemma contrib_hExp_5_317 : contrib hExp (S6.mk 6 0 15 0 6 1) 5 = [] := by rfl
lemma contrib_hExp_5_318 : contrib hExp (S6.mk 6 0 15 6 0 1) 5 = [(S6.mk 1 0 6 5 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 6 5 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_319 : contrib hExp (S6.mk 6 0 17 0 2 3) 5 = [] := by rfl
lemma contrib_hExp_5_320 : contrib hExp (S6.mk 6 0 21 0 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_321 : contrib hExp (S6.mk 6 1 6 4 7 4) 5 = [] := by rfl
lemma contrib_hExp_5_322 : contrib hExp (S6.mk 6 1 8 4 3 6) 5 = [] := by rfl
lemma contrib_hExp_5_323 : contrib hExp (S6.mk 6 1 8 4 9 0) 5 = [] := by rfl
lemma contrib_hExp_5_324 : contrib hExp (S6.mk 6 1 8 10 3 0) 5 = [] := by rfl
lemma contrib_hExp_5_325 : contrib hExp (S6.mk 6 1 10 4 5 2) 5 = [(S6.mk 1 1 1 3 5 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 1 2 4 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 1 3 5 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 1 2 4 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_326 : contrib hExp (S6.mk 6 1 12 4 1 4) 5 = [(S6.mk 1 1 3 3 1 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 3 2 0 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 1 3 3 1 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 3 2 0 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 0 2 1 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_327 : contrib hExp (S6.mk 6 1 14 4 3 0) 5 = [] := by rfl
lemma contrib_hExp_5_328 : contrib hExp (S6.mk 6 2 9 2 2 7) 5 = [(S6.mk 1 2 0 1 2 7, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 3 0 0 8, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 0 1 7, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 0 1 2 7, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 0 1 7, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_329 : contrib hExp (S6.mk 6 2 9 2 8 1) 5 = [(S6.mk 1 2 0 1 8 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 3 0 6 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 0 7 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 0 1 8 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 0 7 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_330 : contrib hExp (S6.mk 6 2 9 8 2 1) 5 = [(S6.mk 1 2 0 7 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 3 6 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 6 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 0 7 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 6 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_331 : contrib hExp (S6.mk 6 2 15 2 2 1) 5 = [(S6.mk 1 2 6 1 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 9 0 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 6 0 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 6 1 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 6 0 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_332 : contrib hExp (S6.mk 6 3 10 0 1 8) 5 = [] := by rfl
lemma contrib_hExp_5_333 : contrib hExp (S6.mk 6 3 10 6 1 2) 5 = [(S6.mk 1 3 1 5 1 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 1 4 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 3 1 5 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 1 4 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_334 : contrib hExp (S6.mk 6 3 16 0 1 2) 5 = [] := by rfl
lemma contrib_hExp_5_335 : contrib hExp (S6.mk 6 4 11 4 0 3) 5 = [(S6.mk 1 4 2 3 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 4 2 3 0 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_336 : contrib hExp (S6.mk 6 5 8 2 1 6) 5 = [] := by rfl
lemma contrib_hExp_5_337 : contrib hExp (S6.mk 6 5 8 8 1 0) 5 = [] := by rfl
lemma contrib_hExp_5_338 : contrib hExp (S6.mk 6 5 14 2 1 0) 5 = [] := by rfl
lemma contrib_hExp_5_339 : contrib hExp (S6.mk 6 6 9 0 0 7) 5 = [] := by rfl
lemma contrib_hExp_5_340 : contrib hExp (S6.mk 6 6 9 6 0 1) 5 = [(S6.mk 1 6 0 5 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 6 0 5 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_341 : contrib hExp (S6.mk 6 8 9 2 2 1) 5 = [(S6.mk 1 8 0 1 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 6 3 0 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 7 0 0 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 1 8 0 1 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 7 0 0 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_342 : contrib hExp (S6.mk 7 0 6 1 6 8) 5 = [] := by rfl
lemma contrib_hExp_5_343 : contrib hExp (S6.mk 7 0 6 1 12 2) 5 = [] := by rfl
lemma contrib_hExp_5_344 : contrib hExp (S6.mk 7 0 6 7 6 2) 5 = [] := by rfl
lemma contrib_hExp_5_345 : contrib hExp (S6.mk 7 0 8 1 2 10) 5 = [] := by rfl
lemma contrib_hExp_5_346 : contrib hExp (S6.mk 7 0 8 1 8 4) 5 = [] := by rfl
lemma contrib_hExp_5_347 : contrib hExp (S6.mk 7 0 8 7 2 4) 5 = [] := by rfl
lemma contrib_hExp_5_348 : contrib hExp (S6.mk 7 0 10 1 4 6) 5 = [(S6.mk 2 0 1 0 4 6, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 1 0 4 6, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_349 : contrib hExp (S6.mk 7 0 10 1 10 0) 5 = [] := by rfl
lemma contrib_hExp_5_350 : contrib hExp (S6.mk 7 0 10 7 4 0) 5 = [] := by rfl
lemma contrib_hExp_5_351 : contrib hExp (S6.mk 7 0 12 1 0 8) 5 = [(S6.mk 2 0 3 0 0 8, 8, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 3 0 0 8, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_352 : contrib hExp (S6.mk 7 0 12 1 6 2) 5 = [(S6.mk 2 0 3 0 6 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 3 0 6 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_353 : contrib hExp (S6.mk 7 0 12 7 0 2) 5 = [(S6.mk 2 0 3 6 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 3 6 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 0 5 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_354 : contrib hExp (S6.mk 7 0 14 1 2 4) 5 = [(S6.mk 2 0 5 0 2 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 0 5 0 2 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_355 : contrib hExp (S6.mk 7 0 16 1 4 0) 5 = [] := by rfl
lemma contrib_hExp_5_356 : contrib hExp (S6.mk 7 1 9 5 1 5) 5 = [(S6.mk 0 0 3 4 0 6, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 0 4 1 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 3 4 0 6, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 0 3 0 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 0 4 1 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 0 3 0 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_357 : contrib hExp (S6.mk 7 1 11 5 3 1) 5 = [(S6.mk 0 0 5 4 2 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 2 4 3 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 0 5 4 2 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 2 3 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 1 2 4 3 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 2 3 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_358 : contrib hExp (S6.mk 7 2 6 3 2 8) 5 = [(S6.mk 0 1 0 2 1 9, 9, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 2 1 9, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 1 0 9, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_359 : contrib hExp (S6.mk 7 2 6 3 8 2) 5 = [(S6.mk 0 1 0 2 7 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 2 7 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 1 6 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_360 : contrib hExp (S6.mk 7 2 6 9 2 2) 5 = [(S6.mk 0 1 0 8 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 0 8 1 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 7 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_361 : contrib hExp (S6.mk 7 2 8 3 4 4) 5 = [(S6.mk 0 1 2 2 3 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 2 2 3 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 2 1 2 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_362 : contrib hExp (S6.mk 7 2 10 3 6 0) 5 = [(S6.mk 0 1 4 2 5 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 4 2 5 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 4 1 4 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_363 : contrib hExp (S6.mk 7 2 12 3 2 2) 5 = [(S6.mk 0 1 6 2 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 3 2 2 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 1 6 2 1 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 6 1 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 3 1 1 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 2 3 2 2 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 3 1 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 7 2 0 1 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_364 : contrib hExp (S6.mk 7 3 7 1 1 9) 5 = [(S6.mk 0 2 1 0 0 10, 10, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 1 0 0 10, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_365 : contrib hExp (S6.mk 7 3 9 1 3 5) 5 = [(S6.mk 0 2 3 0 2 6, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 0 0 3 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 3 0 2 6, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 0 0 3 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_366 : contrib hExp (S6.mk 7 3 11 1 5 1) 5 = [(S6.mk 0 2 5 0 4 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 2 0 5 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 5 0 4 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 2 0 5 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_367 : contrib hExp (S6.mk 7 3 13 1 1 3) 5 = [(S6.mk 0 2 7 0 0 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 4 0 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 2 7 0 0 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 2 3 4 0 1 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_368 : contrib hExp (S6.mk 7 4 6 5 4 2) 5 = [(S6.mk 0 3 0 4 3 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 0 4 3 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 0 3 2 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_369 : contrib hExp (S6.mk 7 4 10 5 2 0) 5 = [(S6.mk 0 3 4 4 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 3 4 4 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 4 3 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_370 : contrib hExp (S6.mk 7 5 11 3 1 1) 5 = [(S6.mk 0 4 5 2 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 2 5 2 2 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 0 4 5 2 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 2 1 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 2 5 2 2 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 2 1 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_371 : contrib hExp (S6.mk 7 6 6 1 6 2) 5 = [(S6.mk 0 5 0 0 5 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 0 0 5 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_372 : contrib hExp (S6.mk 7 6 8 1 2 4) 5 = [(S6.mk 0 5 2 0 1 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 0 5 2 0 1 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_373 : contrib hExp (S6.mk 8 0 7 2 4 7) 5 = [] := by rfl
lemma contrib_hExp_5_374 : contrib hExp (S6.mk 8 0 7 2 10 1) 5 = [] := by rfl
lemma contrib_hExp_5_375 : contrib hExp (S6.mk 8 0 7 8 4 1) 5 = [] := by rfl
lemma contrib_hExp_5_376 : contrib hExp (S6.mk 8 1 6 6 1 6) 5 = [(S6.mk 1 0 0 5 0 7, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 5 0 7, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_377 : contrib hExp (S6.mk 8 1 6 6 7 0) 5 = [(S6.mk 1 0 0 5 6 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 5 6 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_378 : contrib hExp (S6.mk 8 1 6 12 1 0) 5 = [(S6.mk 1 0 0 11 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 0 11 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_379 : contrib hExp (S6.mk 8 1 8 6 3 2) 5 = [(S6.mk 1 0 2 5 2 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 2 5 2 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_380 : contrib hExp (S6.mk 8 1 12 6 1 0) 5 = [(S6.mk 1 0 6 5 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 0 6 5 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_381 : contrib hExp (S6.mk 8 3 6 2 3 6) 5 = [(S6.mk 1 2 0 1 2 7, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 0 1 2 7, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 0 1 7, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_382 : contrib hExp (S6.mk 8 3 6 2 9 0) 5 = [(S6.mk 1 2 0 1 8 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 0 1 8 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 0 7 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_383 : contrib hExp (S6.mk 8 3 6 8 3 0) 5 = [(S6.mk 1 2 0 7 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 2 0 7 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 6 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_384 : contrib hExp (S6.mk 8 5 6 4 5 0) 5 = [(S6.mk 1 4 0 3 4 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 4 0 3 4 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 3 0 2 3 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_385 : contrib hExp (S6.mk 8 5 8 4 1 2) 5 = [(S6.mk 1 4 2 3 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 1 4 2 3 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_386 : contrib hExp (S6.mk 10 0 7 4 4 3) 5 = [(S6.mk 0 0 1 4 4 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_387 : contrib hExp (S6.mk 10 0 9 4 0 5) 5 = [(S6.mk 0 0 3 4 0 6, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 0 3 0 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 0 3 0 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_388 : contrib hExp (S6.mk 10 0 11 4 2 1) 5 = [(S6.mk 0 0 5 4 2 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 2 3 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 2 3 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_389 : contrib hExp (S6.mk 10 1 6 2 1 8) 5 = [(S6.mk 0 1 0 2 1 9, 9, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 1 0 9, 9, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 1 0 9, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_390 : contrib hExp (S6.mk 10 1 6 2 7 2) 5 = [(S6.mk 0 1 0 2 7 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 1 6 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 1 6 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_391 : contrib hExp (S6.mk 10 1 6 8 1 2) 5 = [(S6.mk 0 1 0 8 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 7 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 0 7 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_392 : contrib hExp (S6.mk 10 1 8 2 3 4) 5 = [(S6.mk 0 1 2 2 3 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 2 1 2 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 2 1 2 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_393 : contrib hExp (S6.mk 10 1 10 2 5 0) 5 = [(S6.mk 0 1 4 2 5 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 4 1 4 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 4 1 4 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_394 : contrib hExp (S6.mk 10 1 12 2 1 2) 5 = [(S6.mk 0 1 6 2 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 6 1 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 3 1 1 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 3 0 6 1 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 3 0 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 3 1 1 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 3 0 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 0 0 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_395 : contrib hExp (S6.mk 10 2 7 0 0 9) 5 = [(S6.mk 0 2 1 0 0 10, 10, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_396 : contrib hExp (S6.mk 10 2 7 0 6 3) 5 = [(S6.mk 0 2 1 0 6 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_397 : contrib hExp (S6.mk 10 2 7 6 0 3) 5 = [(S6.mk 0 2 1 6 0 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_398 : contrib hExp (S6.mk 10 2 9 0 2 5) 5 = [(S6.mk 0 2 3 0 2 6, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_399 : contrib hExp (S6.mk 10 2 11 0 4 1) 5 = [(S6.mk 0 2 5 0 4 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_400 : contrib hExp (S6.mk 10 3 6 4 3 2) 5 = [(S6.mk 0 3 0 4 3 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 0 3 2 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 0 3 2 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 0 2 1 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_401 : contrib hExp (S6.mk 10 3 10 4 1 0) 5 = [(S6.mk 0 3 4 4 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 4 3 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 2 4 3 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_402 : contrib hExp (S6.mk 10 4 7 2 2 3) 5 = [(S6.mk 0 4 1 2 2 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 1 1 1 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 3 1 1 1 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 1 0 0 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_403 : contrib hExp (S6.mk 10 4 11 2 0 1) 5 = [(S6.mk 0 4 5 2 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 2 1 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 2 1 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_404 : contrib hExp (S6.mk 10 5 6 0 5 2) 5 = [(S6.mk 0 5 0 0 5 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_405 : contrib hExp (S6.mk 10 5 8 0 1 4) 5 = [(S6.mk 0 5 2 0 1 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_406 : contrib hExp (S6.mk 10 5 10 0 3 0) 5 = [(S6.mk 0 5 4 0 3 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_407 : contrib hExp (S6.mk 10 7 6 2 1 2) 5 = [(S6.mk 0 7 0 2 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 3 6 0 1 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 3 6 0 1 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_408 : contrib hExp (S6.mk 10 8 7 0 0 3) 5 = [(S6.mk 0 8 1 0 0 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_409 : contrib hExp (S6.mk 11 0 6 5 0 6) 5 = [(S6.mk 1 0 0 5 0 7, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_410 : contrib hExp (S6.mk 11 0 6 5 6 0) 5 = [(S6.mk 1 0 0 5 6 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_411 : contrib hExp (S6.mk 11 0 6 11 0 0) 5 = [(S6.mk 1 0 0 11 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_412 : contrib hExp (S6.mk 11 1 7 3 5 1) 5 = [(S6.mk 1 1 1 3 5 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 1 2 4 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 1 2 4 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_413 : contrib hExp (S6.mk 11 1 9 3 1 3) 5 = [(S6.mk 1 1 3 3 1 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 3 2 0 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 0 2 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 4 0 3 2 0 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 0 1 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 0 2 1 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 0 1 0 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_414 : contrib hExp (S6.mk 11 2 6 1 2 6) 5 = [(S6.mk 1 2 0 1 2 7, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 0 1 7, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 0 1 7, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_415 : contrib hExp (S6.mk 11 2 6 1 8 0) 5 = [(S6.mk 1 2 0 1 8 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 0 7 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 0 7 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_416 : contrib hExp (S6.mk 11 2 6 7 2 0) 5 = [(S6.mk 1 2 0 7 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 6 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 0 6 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 0 5 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_417 : contrib hExp (S6.mk 11 2 8 1 4 2) 5 = [(S6.mk 1 2 2 1 4 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 2 0 3 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 2 0 3 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_418 : contrib hExp (S6.mk 11 2 10 1 0 4) 5 = [(S6.mk 1 2 4 1 0 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 1 0 0 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 1 0 0 4, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_419 : contrib hExp (S6.mk 11 2 12 1 2 0) 5 = [(S6.mk 1 2 6 1 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 6 0 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 1 6 0 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_420 : contrib hExp (S6.mk 11 3 7 5 1 1) 5 = [(S6.mk 1 3 1 5 1 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 1 4 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 2 1 4 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_421 : contrib hExp (S6.mk 11 4 8 3 0 2) 5 = [(S6.mk 1 4 2 3 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_422 : contrib hExp (S6.mk 11 5 7 1 3 1) 5 = [(S6.mk 1 5 1 1 3 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 4 1 0 2 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 4 1 0 2 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_423 : contrib hExp (S6.mk 11 6 6 5 0 0) 5 = [(S6.mk 1 6 0 5 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_424 : contrib hExp (S6.mk 11 8 6 1 2 0) 5 = [(S6.mk 1 8 0 1 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 4 7 0 0 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 4 7 0 0 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_425 : contrib hExp (S6.mk 12 0 1 0 4 11) 5 = [] := by rfl
lemma contrib_hExp_5_426 : contrib hExp (S6.mk 12 0 1 0 10 5) 5 = [] := by rfl
lemma contrib_hExp_5_427 : contrib hExp (S6.mk 12 0 1 6 4 5) 5 = [] := by rfl
lemma contrib_hExp_5_428 : contrib hExp (S6.mk 12 0 3 0 0 13) 5 = [] := by rfl
lemma contrib_hExp_5_429 : contrib hExp (S6.mk 12 0 3 0 6 7) 5 = [] := by rfl
lemma contrib_hExp_5_430 : contrib hExp (S6.mk 12 0 3 0 12 1) 5 = [] := by rfl
lemma contrib_hExp_5_431 : contrib hExp (S6.mk 12 0 3 6 0 7) 5 = [] := by rfl
lemma contrib_hExp_5_432 : contrib hExp (S6.mk 12 0 3 6 6 1) 5 = [] := by rfl
lemma contrib_hExp_5_433 : contrib hExp (S6.mk 12 0 3 12 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_434 : contrib hExp (S6.mk 12 0 5 0 2 9) 5 = [] := by rfl
lemma contrib_hExp_5_435 : contrib hExp (S6.mk 12 0 5 0 8 3) 5 = [] := by rfl
lemma contrib_hExp_5_436 : contrib hExp (S6.mk 12 0 5 6 2 3) 5 = [] := by rfl
lemma contrib_hExp_5_437 : contrib hExp (S6.mk 12 0 7 0 4 5) 5 = [(S6.mk 2 0 1 0 4 6, 6, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_438 : contrib hExp (S6.mk 12 0 9 0 0 7) 5 = [(S6.mk 2 0 3 0 0 8, 8, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_439 : contrib hExp (S6.mk 12 0 9 0 6 1) 5 = [(S6.mk 2 0 3 0 6 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_440 : contrib hExp (S6.mk 12 0 9 6 0 1) 5 = [(S6.mk 2 0 3 6 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 0 5 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 0 5 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_441 : contrib hExp (S6.mk 12 0 11 0 2 3) 5 = [(S6.mk 2 0 5 0 2 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_442 : contrib hExp (S6.mk 12 0 15 0 0 1) 5 = [(S6.mk 2 0 9 0 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_443 : contrib hExp (S6.mk 12 1 0 4 1 10) 5 = [] := by rfl
lemma contrib_hExp_5_444 : contrib hExp (S6.mk 12 1 0 4 7 4) 5 = [] := by rfl
lemma contrib_hExp_5_445 : contrib hExp (S6.mk 12 1 2 4 3 6) 5 = [] := by rfl
lemma contrib_hExp_5_446 : contrib hExp (S6.mk 12 1 2 4 9 0) 5 = [] := by rfl
lemma contrib_hExp_5_447 : contrib hExp (S6.mk 12 1 2 10 3 0) 5 = [] := by rfl
lemma contrib_hExp_5_448 : contrib hExp (S6.mk 12 1 4 4 5 2) 5 = [] := by rfl
lemma contrib_hExp_5_449 : contrib hExp (S6.mk 12 1 6 4 1 4) 5 = [(S6.mk 2 1 0 4 1 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 0 3 0 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 0 3 0 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_450 : contrib hExp (S6.mk 12 1 8 4 3 0) 5 = [(S6.mk 2 1 2 4 3 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 2 3 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 0 2 3 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_451 : contrib hExp (S6.mk 12 2 1 2 0 11) 5 = [] := by rfl
lemma contrib_hExp_5_452 : contrib hExp (S6.mk 12 2 3 2 2 7) 5 = [] := by rfl
lemma contrib_hExp_5_453 : contrib hExp (S6.mk 12 2 3 2 8 1) 5 = [] := by rfl
lemma contrib_hExp_5_454 : contrib hExp (S6.mk 12 2 3 8 2 1) 5 = [] := by rfl
lemma contrib_hExp_5_455 : contrib hExp (S6.mk 12 2 5 2 4 3) 5 = [] := by rfl
lemma contrib_hExp_5_456 : contrib hExp (S6.mk 12 2 9 2 2 1) 5 = [(S6.mk 2 2 3 2 2 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 3 1 1 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 7 2 0 1 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 5 1 3 1 1 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 3 0 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 0 0 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 7 2 0 1 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 0 0 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_457 : contrib hExp (S6.mk 12 3 0 0 3 10) 5 = [] := by rfl
lemma contrib_hExp_5_458 : contrib hExp (S6.mk 12 3 0 0 9 4) 5 = [] := by rfl
lemma contrib_hExp_5_459 : contrib hExp (S6.mk 12 3 0 6 3 4) 5 = [] := by rfl
lemma contrib_hExp_5_460 : contrib hExp (S6.mk 12 3 2 0 5 6) 5 = [] := by rfl
lemma contrib_hExp_5_461 : contrib hExp (S6.mk 12 3 2 0 11 0) 5 = [] := by rfl
lemma contrib_hExp_5_462 : contrib hExp (S6.mk 12 3 2 6 5 0) 5 = [] := by rfl
lemma contrib_hExp_5_463 : contrib hExp (S6.mk 12 3 4 0 1 8) 5 = [] := by rfl
lemma contrib_hExp_5_464 : contrib hExp (S6.mk 12 3 4 0 7 2) 5 = [] := by rfl
lemma contrib_hExp_5_465 : contrib hExp (S6.mk 12 3 4 6 1 2) 5 = [] := by rfl
lemma contrib_hExp_5_466 : contrib hExp (S6.mk 12 3 6 0 3 4) 5 = [(S6.mk 2 3 0 0 3 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_467 : contrib hExp (S6.mk 12 3 8 0 5 0) 5 = [(S6.mk 2 3 2 0 5 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_468 : contrib hExp (S6.mk 12 3 10 0 1 2) 5 = [(S6.mk 2 3 4 0 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_469 : contrib hExp (S6.mk 12 4 1 4 2 5) 5 = [] := by rfl
lemma contrib_hExp_5_470 : contrib hExp (S6.mk 12 4 3 4 4 1) 5 = [] := by rfl
lemma contrib_hExp_5_471 : contrib hExp (S6.mk 12 4 5 4 0 3) 5 = [] := by rfl
lemma contrib_hExp_5_472 : contrib hExp (S6.mk 12 5 0 2 5 4) 5 = [] := by rfl
lemma contrib_hExp_5_473 : contrib hExp (S6.mk 12 5 2 2 1 6) 5 = [] := by rfl
lemma contrib_hExp_5_474 : contrib hExp (S6.mk 12 5 2 2 7 0) 5 = [] := by rfl
lemma contrib_hExp_5_475 : contrib hExp (S6.mk 12 5 2 8 1 0) 5 = [] := by rfl
lemma contrib_hExp_5_476 : contrib hExp (S6.mk 12 5 4 2 3 2) 5 = [] := by rfl
lemma contrib_hExp_5_477 : contrib hExp (S6.mk 12 5 8 2 1 0) 5 = [(S6.mk 2 5 2 2 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 2 1 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 5 4 2 1 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_478 : contrib hExp (S6.mk 12 6 1 0 4 5) 5 = [] := by rfl
lemma contrib_hExp_5_479 : contrib hExp (S6.mk 12 6 3 0 0 7) 5 = [] := by rfl
lemma contrib_hExp_5_480 : contrib hExp (S6.mk 12 6 3 0 6 1) 5 = [] := by rfl
lemma contrib_hExp_5_481 : contrib hExp (S6.mk 12 6 3 6 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_482 : contrib hExp (S6.mk 12 6 5 0 2 3) 5 = [] := by rfl
lemma contrib_hExp_5_483 : contrib hExp (S6.mk 12 6 9 0 0 1) 5 = [(S6.mk 2 6 3 0 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_484 : contrib hExp (S6.mk 12 7 0 4 1 4) 5 = [] := by rfl
lemma contrib_hExp_5_485 : contrib hExp (S6.mk 12 7 2 4 3 0) 5 = [] := by rfl
lemma contrib_hExp_5_486 : contrib hExp (S6.mk 12 8 1 2 0 5) 5 = [] := by rfl
lemma contrib_hExp_5_487 : contrib hExp (S6.mk 12 8 3 2 2 1) 5 = [] := by rfl
lemma contrib_hExp_5_488 : contrib hExp (S6.mk 12 9 0 0 3 4) 5 = [] := by rfl
lemma contrib_hExp_5_489 : contrib hExp (S6.mk 12 9 2 0 5 0) 5 = [] := by rfl
lemma contrib_hExp_5_490 : contrib hExp (S6.mk 12 9 4 0 1 2) 5 = [] := by rfl
lemma contrib_hExp_5_491 : contrib hExp (S6.mk 12 11 2 2 1 0) 5 = [] := by rfl
lemma contrib_hExp_5_492 : contrib hExp (S6.mk 12 12 3 0 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_493 : contrib hExp (S6.mk 13 0 0 1 6 8) 5 = [] := by rfl
lemma contrib_hExp_5_494 : contrib hExp (S6.mk 13 0 0 1 12 2) 5 = [] := by rfl
lemma contrib_hExp_5_495 : contrib hExp (S6.mk 13 0 0 7 0 8) 5 = [] := by rfl
lemma contrib_hExp_5_496 : contrib hExp (S6.mk 13 0 0 7 6 2) 5 = [] := by rfl
lemma contrib_hExp_5_497 : contrib hExp (S6.mk 13 0 2 1 2 10) 5 = [] := by rfl
lemma contrib_hExp_5_498 : contrib hExp (S6.mk 13 0 2 1 8 4) 5 = [] := by rfl
lemma contrib_hExp_5_499 : contrib hExp (S6.mk 13 0 2 7 2 4) 5 = [] := by rfl
lemma contrib_hExp_5_500 : contrib hExp (S6.mk 13 0 4 1 4 6) 5 = [] := by rfl
lemma contrib_hExp_5_501 : contrib hExp (S6.mk 13 0 4 1 10 0) 5 = [] := by rfl
lemma contrib_hExp_5_502 : contrib hExp (S6.mk 13 0 4 7 4 0) 5 = [] := by rfl
lemma contrib_hExp_5_503 : contrib hExp (S6.mk 13 0 6 1 0 8) 5 = [(S6.mk 3 0 0 1 0 9, 9, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_504 : contrib hExp (S6.mk 13 0 6 1 6 2) 5 = [(S6.mk 3 0 0 1 6 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_505 : contrib hExp (S6.mk 13 0 6 7 0 2) 5 = [(S6.mk 3 0 0 7 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_506 : contrib hExp (S6.mk 13 0 8 1 2 4) 5 = [(S6.mk 3 0 2 1 2 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_507 : contrib hExp (S6.mk 13 0 10 1 4 0) 5 = [(S6.mk 3 0 4 1 4 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_508 : contrib hExp (S6.mk 13 0 12 1 0 2) 5 = [(S6.mk 3 0 6 1 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 3 0 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 3 0 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_509 : contrib hExp (S6.mk 13 1 1 5 5 3) 5 = [] := by rfl
lemma contrib_hExp_5_510 : contrib hExp (S6.mk 13 1 3 5 1 5) 5 = [] := by rfl
lemma contrib_hExp_5_511 : contrib hExp (S6.mk 13 1 5 5 3 1) 5 = [] := by rfl
lemma contrib_hExp_5_512 : contrib hExp (S6.mk 13 2 0 3 2 8) 5 = [] := by rfl
lemma contrib_hExp_5_513 : contrib hExp (S6.mk 13 2 0 3 8 2) 5 = [] := by rfl
lemma contrib_hExp_5_514 : contrib hExp (S6.mk 13 2 0 9 2 2) 5 = [] := by rfl
lemma contrib_hExp_5_515 : contrib hExp (S6.mk 13 2 2 3 4 4) 5 = [] := by rfl
lemma contrib_hExp_5_516 : contrib hExp (S6.mk 13 2 4 3 0 6) 5 = [] := by rfl
lemma contrib_hExp_5_517 : contrib hExp (S6.mk 13 2 4 3 6 0) 5 = [] := by rfl
lemma contrib_hExp_5_518 : contrib hExp (S6.mk 13 2 4 9 0 0) 5 = [] := by rfl
lemma contrib_hExp_5_519 : contrib hExp (S6.mk 13 2 6 3 2 2) 5 = [(S6.mk 3 2 0 3 2 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 0 2 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 6 1 0 2 1 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 0 1 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_520 : contrib hExp (S6.mk 13 2 10 3 0 0) 5 = [(S6.mk 3 2 4 3 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_521 : contrib hExp (S6.mk 13 3 1 1 1 9) 5 = [] := by rfl
lemma contrib_hExp_5_522 : contrib hExp (S6.mk 13 3 1 1 7 3) 5 = [] := by rfl
lemma contrib_hExp_5_523 : contrib hExp (S6.mk 13 3 1 7 1 3) 5 = [] := by rfl
lemma contrib_hExp_5_524 : contrib hExp (S6.mk 13 3 3 1 3 5) 5 = [] := by rfl
lemma contrib_hExp_5_525 : contrib hExp (S6.mk 13 3 5 1 5 1) 5 = [] := by rfl
lemma contrib_hExp_5_526 : contrib hExp (S6.mk 13 3 7 1 1 3) 5 = [(S6.mk 3 3 1 1 1 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 1 0 0 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 6 2 1 0 0 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_527 : contrib hExp (S6.mk 13 4 0 5 4 2) 5 = [] := by rfl
lemma contrib_hExp_5_528 : contrib hExp (S6.mk 13 4 2 5 0 4) 5 = [] := by rfl
lemma contrib_hExp_5_529 : contrib hExp (S6.mk 13 4 4 5 2 0) 5 = [] := by rfl
lemma contrib_hExp_5_530 : contrib hExp (S6.mk 13 5 1 3 3 3) 5 = [] := by rfl
lemma contrib_hExp_5_531 : contrib hExp (S6.mk 13 5 5 3 1 1) 5 = [] := by rfl
lemma contrib_hExp_5_532 : contrib hExp (S6.mk 13 6 0 1 0 8) 5 = [] := by rfl
lemma contrib_hExp_5_533 : contrib hExp (S6.mk 13 6 0 1 6 2) 5 = [] := by rfl
lemma contrib_hExp_5_534 : contrib hExp (S6.mk 13 6 0 7 0 2) 5 = [] := by rfl
lemma contrib_hExp_5_535 : contrib hExp (S6.mk 13 6 2 1 2 4) 5 = [] := by rfl
lemma contrib_hExp_5_536 : contrib hExp (S6.mk 13 6 4 1 4 0) 5 = [] := by rfl
lemma contrib_hExp_5_537 : contrib hExp (S6.mk 13 6 6 1 0 2) 5 = [(S6.mk 3 6 0 1 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_538 : contrib hExp (S6.mk 13 8 0 3 2 2) 5 = [] := by rfl
lemma contrib_hExp_5_539 : contrib hExp (S6.mk 13 8 4 3 0 0) 5 = [] := by rfl
lemma contrib_hExp_5_540 : contrib hExp (S6.mk 13 9 1 1 1 3) 5 = [] := by rfl
lemma contrib_hExp_5_541 : contrib hExp (S6.mk 13 12 0 1 0 2) 5 = [] := by rfl
lemma contrib_hExp_5_542 : contrib hExp (S6.mk 14 0 1 2 4 7) 5 = [] := by rfl
lemma contrib_hExp_5_543 : contrib hExp (S6.mk 14 0 1 2 10 1) 5 = [] := by rfl
lemma contrib_hExp_5_544 : contrib hExp (S6.mk 14 0 1 8 4 1) 5 = [] := by rfl
lemma contrib_hExp_5_545 : contrib hExp (S6.mk 14 0 3 2 0 9) 5 = [] := by rfl
lemma contrib_hExp_5_546 : contrib hExp (S6.mk 14 0 3 2 6 3) 5 = [] := by rfl
lemma contrib_hExp_5_547 : contrib hExp (S6.mk 14 0 3 8 0 3) 5 = [] := by rfl
lemma contrib_hExp_5_548 : contrib hExp (S6.mk 14 0 5 2 2 5) 5 = [] := by rfl
lemma contrib_hExp_5_549 : contrib hExp (S6.mk 14 0 7 2 4 1) 5 = [(S6.mk 4 0 1 2 4 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_550 : contrib hExp (S6.mk 14 0 9 2 0 3) 5 = [(S6.mk 4 0 3 2 0 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 0 1 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 0 1 0 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_551 : contrib hExp (S6.mk 14 1 0 0 1 12) 5 = [] := by rfl
lemma contrib_hExp_5_552 : contrib hExp (S6.mk 14 1 0 0 7 6) 5 = [] := by rfl
lemma contrib_hExp_5_553 : contrib hExp (S6.mk 14 1 0 0 13 0) 5 = [] := by rfl
lemma contrib_hExp_5_554 : contrib hExp (S6.mk 14 1 0 6 1 6) 5 = [] := by rfl
lemma contrib_hExp_5_555 : contrib hExp (S6.mk 14 1 0 6 7 0) 5 = [] := by rfl
lemma contrib_hExp_5_556 : contrib hExp (S6.mk 14 1 0 12 1 0) 5 = [] := by rfl
lemma contrib_hExp_5_557 : contrib hExp (S6.mk 14 1 2 0 3 8) 5 = [] := by rfl
lemma contrib_hExp_5_558 : contrib hExp (S6.mk 14 1 2 0 9 2) 5 = [] := by rfl
lemma contrib_hExp_5_559 : contrib hExp (S6.mk 14 1 2 6 3 2) 5 = [] := by rfl
lemma contrib_hExp_5_560 : contrib hExp (S6.mk 14 1 4 0 5 4) 5 = [] := by rfl
lemma contrib_hExp_5_561 : contrib hExp (S6.mk 14 1 6 0 1 6) 5 = [(S6.mk 4 1 0 0 1 7, 7, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_562 : contrib hExp (S6.mk 14 1 6 0 7 0) 5 = [(S6.mk 4 1 0 0 7 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_563 : contrib hExp (S6.mk 14 1 6 6 1 0) 5 = [(S6.mk 4 1 0 6 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 0 5 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 7 0 0 5 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_564 : contrib hExp (S6.mk 14 1 8 0 3 2) 5 = [(S6.mk 4 1 2 0 3 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_565 : contrib hExp (S6.mk 14 1 12 0 1 0) 5 = [(S6.mk 4 1 6 0 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_566 : contrib hExp (S6.mk 14 2 1 4 0 7) 5 = [] := by rfl
lemma contrib_hExp_5_567 : contrib hExp (S6.mk 14 2 1 4 6 1) 5 = [] := by rfl
lemma contrib_hExp_5_568 : contrib hExp (S6.mk 14 2 1 10 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_569 : contrib hExp (S6.mk 14 2 3 4 2 3) 5 = [] := by rfl
lemma contrib_hExp_5_570 : contrib hExp (S6.mk 14 2 7 4 0 1) 5 = [(S6.mk 4 2 1 4 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_571 : contrib hExp (S6.mk 14 3 0 2 3 6) 5 = [] := by rfl
lemma contrib_hExp_5_572 : contrib hExp (S6.mk 14 3 0 2 9 0) 5 = [] := by rfl
lemma contrib_hExp_5_573 : contrib hExp (S6.mk 14 3 0 8 3 0) 5 = [] := by rfl
lemma contrib_hExp_5_574 : contrib hExp (S6.mk 14 3 2 2 5 2) 5 = [] := by rfl
lemma contrib_hExp_5_575 : contrib hExp (S6.mk 14 3 4 2 1 4) 5 = [] := by rfl
lemma contrib_hExp_5_576 : contrib hExp (S6.mk 14 3 6 2 3 0) 5 = [(S6.mk 4 3 0 2 3 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 7 2 0 1 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 7 2 0 1 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 0 0 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_577 : contrib hExp (S6.mk 14 4 1 0 2 7) 5 = [] := by rfl
lemma contrib_hExp_5_578 : contrib hExp (S6.mk 14 4 1 0 8 1) 5 = [] := by rfl
lemma contrib_hExp_5_579 : contrib hExp (S6.mk 14 4 1 6 2 1) 5 = [] := by rfl
lemma contrib_hExp_5_580 : contrib hExp (S6.mk 14 4 3 0 4 3) 5 = [] := by rfl
lemma contrib_hExp_5_581 : contrib hExp (S6.mk 14 4 5 0 0 5) 5 = [] := by rfl
lemma contrib_hExp_5_582 : contrib hExp (S6.mk 14 4 7 0 2 1) 5 = [(S6.mk 4 4 1 0 2 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_583 : contrib hExp (S6.mk 14 5 0 4 5 0) 5 = [] := by rfl
lemma contrib_hExp_5_584 : contrib hExp (S6.mk 14 5 2 4 1 2) 5 = [] := by rfl
lemma contrib_hExp_5_585 : contrib hExp (S6.mk 14 6 1 2 4 1) 5 = [] := by rfl
lemma contrib_hExp_5_586 : contrib hExp (S6.mk 14 6 3 2 0 3) 5 = [] := by rfl
lemma contrib_hExp_5_587 : contrib hExp (S6.mk 14 7 0 0 1 6) 5 = [] := by rfl
lemma contrib_hExp_5_588 : contrib hExp (S6.mk 14 7 0 0 7 0) 5 = [] := by rfl
lemma contrib_hExp_5_589 : contrib hExp (S6.mk 14 7 0 6 1 0) 5 = [] := by rfl
lemma contrib_hExp_5_590 : contrib hExp (S6.mk 14 7 2 0 3 2) 5 = [] := by rfl
lemma contrib_hExp_5_591 : contrib hExp (S6.mk 14 7 6 0 1 0) 5 = [(S6.mk 4 7 0 0 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_592 : contrib hExp (S6.mk 14 8 1 4 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_593 : contrib hExp (S6.mk 14 9 0 2 3 0) 5 = [] := by rfl
lemma contrib_hExp_5_594 : contrib hExp (S6.mk 14 10 1 0 2 1) 5 = [] := by rfl
lemma contrib_hExp_5_595 : contrib hExp (S6.mk 14 13 0 0 1 0) 5 = [] := by rfl
lemma contrib_hExp_5_596 : contrib hExp (S6.mk 15 0 0 3 0 10) 5 = [] := by rfl
lemma contrib_hExp_5_597 : contrib hExp (S6.mk 15 0 0 3 6 4) 5 = [] := by rfl
lemma contrib_hExp_5_598 : contrib hExp (S6.mk 15 0 2 3 2 6) 5 = [] := by rfl
lemma contrib_hExp_5_599 : contrib hExp (S6.mk 15 0 2 3 8 0) 5 = [] := by rfl
lemma contrib_hExp_5_600 : contrib hExp (S6.mk 15 0 2 9 2 0) 5 = [] := by rfl
lemma contrib_hExp_5_601 : contrib hExp (S6.mk 15 0 4 3 4 2) 5 = [] := by rfl
lemma contrib_hExp_5_602 : contrib hExp (S6.mk 15 0 6 3 0 4) 5 = [(S6.mk 5 0 0 3 0 5, 5, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_603 : contrib hExp (S6.mk 15 0 8 3 2 0) 5 = [(S6.mk 5 0 2 3 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_604 : contrib hExp (S6.mk 15 1 1 1 5 5) 5 = [] := by rfl
lemma contrib_hExp_5_605 : contrib hExp (S6.mk 15 1 3 1 1 7) 5 = [] := by rfl
lemma contrib_hExp_5_606 : contrib hExp (S6.mk 15 1 3 1 7 1) 5 = [] := by rfl
lemma contrib_hExp_5_607 : contrib hExp (S6.mk 15 1 3 7 1 1) 5 = [] := by rfl
lemma contrib_hExp_5_608 : contrib hExp (S6.mk 15 1 5 1 3 3) 5 = [] := by rfl
lemma contrib_hExp_5_609 : contrib hExp (S6.mk 15 1 9 1 1 1) 5 = [(S6.mk 5 1 3 1 1 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 3 0 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 0 0 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (1 : ℕ))) * (1 : ℂ))), (S6.mk 8 0 3 0 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 0 0 1 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_610 : contrib hExp (S6.mk 15 2 0 5 2 4) 5 = [] := by rfl
lemma contrib_hExp_5_611 : contrib hExp (S6.mk 15 2 2 5 4 0) 5 = [] := by rfl
lemma contrib_hExp_5_612 : contrib hExp (S6.mk 15 2 4 5 0 2) 5 = [] := by rfl
lemma contrib_hExp_5_613 : contrib hExp (S6.mk 15 3 1 3 1 5) 5 = [] := by rfl
lemma contrib_hExp_5_614 : contrib hExp (S6.mk 15 3 3 3 3 1) 5 = [] := by rfl
lemma contrib_hExp_5_615 : contrib hExp (S6.mk 15 4 0 1 4 4) 5 = [] := by rfl
lemma contrib_hExp_5_616 : contrib hExp (S6.mk 15 4 2 1 0 6) 5 = [] := by rfl
lemma contrib_hExp_5_617 : contrib hExp (S6.mk 15 4 2 1 6 0) 5 = [] := by rfl
lemma contrib_hExp_5_618 : contrib hExp (S6.mk 15 4 2 7 0 0) 5 = [] := by rfl
lemma contrib_hExp_5_619 : contrib hExp (S6.mk 15 4 4 1 2 2) 5 = [] := by rfl
lemma contrib_hExp_5_620 : contrib hExp (S6.mk 15 4 8 1 0 0) 5 = [(S6.mk 5 4 2 1 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_621 : contrib hExp (S6.mk 15 6 0 3 0 4) 5 = [] := by rfl
lemma contrib_hExp_5_622 : contrib hExp (S6.mk 15 6 2 3 2 0) 5 = [] := by rfl
lemma contrib_hExp_5_623 : contrib hExp (S6.mk 15 7 3 1 1 1) 5 = [] := by rfl
lemma contrib_hExp_5_624 : contrib hExp (S6.mk 15 10 2 1 0 0) 5 = [] := by rfl
lemma contrib_hExp_5_625 : contrib hExp (S6.mk 16 0 1 4 4 3) 5 = [] := by rfl
lemma contrib_hExp_5_626 : contrib hExp (S6.mk 16 0 3 4 0 5) 5 = [] := by rfl
lemma contrib_hExp_5_627 : contrib hExp (S6.mk 16 0 5 4 2 1) 5 = [] := by rfl
lemma contrib_hExp_5_628 : contrib hExp (S6.mk 16 1 0 2 1 8) 5 = [] := by rfl
lemma contrib_hExp_5_629 : contrib hExp (S6.mk 16 1 0 2 7 2) 5 = [] := by rfl
lemma contrib_hExp_5_630 : contrib hExp (S6.mk 16 1 0 8 1 2) 5 = [] := by rfl
lemma contrib_hExp_5_631 : contrib hExp (S6.mk 16 1 2 2 3 4) 5 = [] := by rfl
lemma contrib_hExp_5_632 : contrib hExp (S6.mk 16 1 4 2 5 0) 5 = [] := by rfl
lemma contrib_hExp_5_633 : contrib hExp (S6.mk 16 1 6 2 1 2) 5 = [(S6.mk 6 1 0 2 1 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 0 1 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 9 0 0 1 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_634 : contrib hExp (S6.mk 16 2 1 0 0 9) 5 = [] := by rfl
lemma contrib_hExp_5_635 : contrib hExp (S6.mk 16 2 1 0 6 3) 5 = [] := by rfl
lemma contrib_hExp_5_636 : contrib hExp (S6.mk 16 2 1 6 0 3) 5 = [] := by rfl
lemma contrib_hExp_5_637 : contrib hExp (S6.mk 16 2 3 0 2 5) 5 = [] := by rfl
lemma contrib_hExp_5_638 : contrib hExp (S6.mk 16 2 5 0 4 1) 5 = [] := by rfl
lemma contrib_hExp_5_639 : contrib hExp (S6.mk 16 2 7 0 0 3) 5 = [(S6.mk 6 2 1 0 0 4, 4, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_640 : contrib hExp (S6.mk 16 3 0 4 3 2) 5 = [] := by rfl
lemma contrib_hExp_5_641 : contrib hExp (S6.mk 16 3 4 4 1 0) 5 = [] := by rfl
lemma contrib_hExp_5_642 : contrib hExp (S6.mk 16 4 1 2 2 3) 5 = [] := by rfl
lemma contrib_hExp_5_643 : contrib hExp (S6.mk 16 4 5 2 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_644 : contrib hExp (S6.mk 16 5 0 0 5 2) 5 = [] := by rfl
lemma contrib_hExp_5_645 : contrib hExp (S6.mk 16 5 2 0 1 4) 5 = [] := by rfl
lemma contrib_hExp_5_646 : contrib hExp (S6.mk 16 5 4 0 3 0) 5 = [] := by rfl
lemma contrib_hExp_5_647 : contrib hExp (S6.mk 16 7 0 2 1 2) 5 = [] := by rfl
lemma contrib_hExp_5_648 : contrib hExp (S6.mk 16 8 1 0 0 3) 5 = [] := by rfl
lemma contrib_hExp_5_649 : contrib hExp (S6.mk 17 0 0 5 0 6) 5 = [] := by rfl
lemma contrib_hExp_5_650 : contrib hExp (S6.mk 17 0 0 5 6 0) 5 = [] := by rfl
lemma contrib_hExp_5_651 : contrib hExp (S6.mk 17 0 0 11 0 0) 5 = [] := by rfl
lemma contrib_hExp_5_652 : contrib hExp (S6.mk 17 0 2 5 2 2) 5 = [] := by rfl
lemma contrib_hExp_5_653 : contrib hExp (S6.mk 17 0 6 5 0 0) 5 = [(S6.mk 7 0 0 5 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_654 : contrib hExp (S6.mk 17 1 1 3 5 1) 5 = [] := by rfl
lemma contrib_hExp_5_655 : contrib hExp (S6.mk 17 1 3 3 1 3) 5 = [] := by rfl
lemma contrib_hExp_5_656 : contrib hExp (S6.mk 17 2 0 1 2 6) 5 = [] := by rfl
lemma contrib_hExp_5_657 : contrib hExp (S6.mk 17 2 0 1 8 0) 5 = [] := by rfl
lemma contrib_hExp_5_658 : contrib hExp (S6.mk 17 2 0 7 2 0) 5 = [] := by rfl
lemma contrib_hExp_5_659 : contrib hExp (S6.mk 17 2 2 1 4 2) 5 = [] := by rfl
lemma contrib_hExp_5_660 : contrib hExp (S6.mk 17 2 4 1 0 4) 5 = [] := by rfl
lemma contrib_hExp_5_661 : contrib hExp (S6.mk 17 2 6 1 2 0) 5 = [(S6.mk 7 2 0 1 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 0 0 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 / 2 : ℂ) * (3 : ℕ))) * (1 : ℂ))), (S6.mk 10 1 0 0 1 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_662 : contrib hExp (S6.mk 17 3 1 5 1 1) 5 = [] := by rfl
lemma contrib_hExp_5_663 : contrib hExp (S6.mk 17 4 0 3 4 0) 5 = [] := by rfl
lemma contrib_hExp_5_664 : contrib hExp (S6.mk 17 4 2 3 0 2) 5 = [] := by rfl
lemma contrib_hExp_5_665 : contrib hExp (S6.mk 17 5 1 1 3 1) 5 = [] := by rfl
lemma contrib_hExp_5_666 : contrib hExp (S6.mk 17 6 0 5 0 0) 5 = [] := by rfl
lemma contrib_hExp_5_667 : contrib hExp (S6.mk 17 8 0 1 2 0) 5 = [] := by rfl
lemma contrib_hExp_5_668 : contrib hExp (S6.mk 18 0 1 0 4 5) 5 = [] := by rfl
lemma contrib_hExp_5_669 : contrib hExp (S6.mk 18 0 3 0 0 7) 5 = [] := by rfl
lemma contrib_hExp_5_670 : contrib hExp (S6.mk 18 0 3 0 6 1) 5 = [] := by rfl
lemma contrib_hExp_5_671 : contrib hExp (S6.mk 18 0 3 6 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_672 : contrib hExp (S6.mk 18 0 5 0 2 3) 5 = [] := by rfl
lemma contrib_hExp_5_673 : contrib hExp (S6.mk 18 0 9 0 0 1) 5 = [(S6.mk 8 0 3 0 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_674 : contrib hExp (S6.mk 18 1 0 4 1 4) 5 = [] := by rfl
lemma contrib_hExp_5_675 : contrib hExp (S6.mk 18 1 2 4 3 0) 5 = [] := by rfl
lemma contrib_hExp_5_676 : contrib hExp (S6.mk 18 2 1 2 0 5) 5 = [] := by rfl
lemma contrib_hExp_5_677 : contrib hExp (S6.mk 18 2 3 2 2 1) 5 = [] := by rfl
lemma contrib_hExp_5_678 : contrib hExp (S6.mk 18 3 0 0 3 4) 5 = [] := by rfl
lemma contrib_hExp_5_679 : contrib hExp (S6.mk 18 3 2 0 5 0) 5 = [] := by rfl
lemma contrib_hExp_5_680 : contrib hExp (S6.mk 18 3 4 0 1 2) 5 = [] := by rfl
lemma contrib_hExp_5_681 : contrib hExp (S6.mk 18 5 2 2 1 0) 5 = [] := by rfl
lemma contrib_hExp_5_682 : contrib hExp (S6.mk 18 6 3 0 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_683 : contrib hExp (S6.mk 19 0 0 1 0 8) 5 = [] := by rfl
lemma contrib_hExp_5_684 : contrib hExp (S6.mk 19 0 0 1 6 2) 5 = [] := by rfl
lemma contrib_hExp_5_685 : contrib hExp (S6.mk 19 0 0 7 0 2) 5 = [] := by rfl
lemma contrib_hExp_5_686 : contrib hExp (S6.mk 19 0 2 1 2 4) 5 = [] := by rfl
lemma contrib_hExp_5_687 : contrib hExp (S6.mk 19 0 4 1 4 0) 5 = [] := by rfl
lemma contrib_hExp_5_688 : contrib hExp (S6.mk 19 0 6 1 0 2) 5 = [(S6.mk 9 0 0 1 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_689 : contrib hExp (S6.mk 19 2 0 3 2 2) 5 = [] := by rfl
lemma contrib_hExp_5_690 : contrib hExp (S6.mk 19 2 4 3 0 0) 5 = [] := by rfl
lemma contrib_hExp_5_691 : contrib hExp (S6.mk 19 3 1 1 1 3) 5 = [] := by rfl
lemma contrib_hExp_5_692 : contrib hExp (S6.mk 19 6 0 1 0 2) 5 = [] := by rfl
lemma contrib_hExp_5_693 : contrib hExp (S6.mk 20 0 1 2 4 1) 5 = [] := by rfl
lemma contrib_hExp_5_694 : contrib hExp (S6.mk 20 0 3 2 0 3) 5 = [] := by rfl
lemma contrib_hExp_5_695 : contrib hExp (S6.mk 20 1 0 0 1 6) 5 = [] := by rfl
lemma contrib_hExp_5_696 : contrib hExp (S6.mk 20 1 0 0 7 0) 5 = [] := by rfl
lemma contrib_hExp_5_697 : contrib hExp (S6.mk 20 1 0 6 1 0) 5 = [] := by rfl
lemma contrib_hExp_5_698 : contrib hExp (S6.mk 20 1 2 0 3 2) 5 = [] := by rfl
lemma contrib_hExp_5_699 : contrib hExp (S6.mk 20 1 6 0 1 0) 5 = [(S6.mk 10 1 0 0 1 1, 1, ((((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (6 : ℕ))) * (1 : ℂ)))] := by rfl
lemma contrib_hExp_5_700 : contrib hExp (S6.mk 20 2 1 4 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_701 : contrib hExp (S6.mk 20 3 0 2 3 0) 5 = [] := by rfl
lemma contrib_hExp_5_702 : contrib hExp (S6.mk 20 4 1 0 2 1) 5 = [] := by rfl
lemma contrib_hExp_5_703 : contrib hExp (S6.mk 20 7 0 0 1 0) 5 = [] := by rfl
lemma contrib_hExp_5_704 : contrib hExp (S6.mk 21 0 0 3 0 4) 5 = [] := by rfl
lemma contrib_hExp_5_705 : contrib hExp (S6.mk 21 0 2 3 2 0) 5 = [] := by rfl
lemma contrib_hExp_5_706 : contrib hExp (S6.mk 21 1 3 1 1 1) 5 = [] := by rfl
lemma contrib_hExp_5_707 : contrib hExp (S6.mk 21 4 2 1 0 0) 5 = [] := by rfl
lemma contrib_hExp_5_708 : contrib hExp (S6.mk 22 1 0 2 1 2) 5 = [] := by rfl
lemma contrib_hExp_5_709 : contrib hExp (S6.mk 22 2 1 0 0 3) 5 = [] := by rfl
lemma contrib_hExp_5_710 : contrib hExp (S6.mk 23 0 0 5 0 0) 5 = [] := by rfl
lemma contrib_hExp_5_711 : contrib hExp (S6.mk 23 2 0 1 2 0) 5 = [] := by rfl
lemma contrib_hExp_5_712 : contrib hExp (S6.mk 24 0 3 0 0 1) 5 = [] := by rfl
lemma contrib_hExp_5_713 : contrib hExp (S6.mk 25 0 0 1 0 2) 5 = [] := by rfl
lemma contrib_hExp_5_714 : contrib hExp (S6.mk 26 1 0 0 1 0) 5 = [] := by rfl

lemma contrib_h2Exp3_0_0 : contrib (h2Exp 3) (S6.mk 0 0 9 6 0 13) 0 = [] := by rfl
lemma contrib_h2Exp3_0_1 : contrib (h2Exp 3) (S6.mk 0 0 9 6 6 7) 0 = [(S6.mk 1 0 0 5 1 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_2 : contrib (h2Exp 3) (S6.mk 0 0 9 6 12 1) 0 = [(S6.mk 1 0 0 5 7 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_3 : contrib (h2Exp 3) (S6.mk 0 0 9 12 0 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_4 : contrib (h2Exp 3) (S6.mk 0 0 9 12 6 1) 0 = [(S6.mk 1 0 0 11 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_5 : contrib (h2Exp 3) (S6.mk 0 0 9 18 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_6 : contrib (h2Exp 3) (S6.mk 0 0 11 6 8 3) 0 = [(S6.mk 1 0 2 5 3 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_7 : contrib (h2Exp 3) (S6.mk 0 0 11 12 2 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_8 : contrib (h2Exp 3) (S6.mk 0 0 15 6 0 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_9 : contrib (h2Exp 3) (S6.mk 0 0 15 6 6 1) 0 = [(S6.mk 1 0 6 5 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_10 : contrib (h2Exp 3) (S6.mk 0 0 17 6 2 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_11 : contrib (h2Exp 3) (S6.mk 0 0 21 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_12 : contrib (h2Exp 3) (S6.mk 0 1 12 4 1 10) 0 = [] := by rfl
lemma contrib_h2Exp3_0_13 : contrib (h2Exp 3) (S6.mk 0 1 14 4 3 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_14 : contrib (h2Exp 3) (S6.mk 0 1 16 4 5 2) 0 = [(S6.mk 1 1 7 3 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_15 : contrib (h2Exp 3) (S6.mk 0 1 18 4 1 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_16 : contrib (h2Exp 3) (S6.mk 0 2 11 2 4 9) 0 = [] := by rfl
lemma contrib_h2Exp3_0_17 : contrib (h2Exp 3) (S6.mk 0 2 11 2 10 3) 0 = [(S6.mk 1 2 2 1 5 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_18 : contrib (h2Exp 3) (S6.mk 0 2 11 8 4 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_19 : contrib (h2Exp 3) (S6.mk 0 2 13 2 0 11) 0 = [] := by rfl
lemma contrib_h2Exp3_0_20 : contrib (h2Exp 3) (S6.mk 0 2 15 2 2 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_21 : contrib (h2Exp 3) (S6.mk 0 2 17 2 4 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_22 : contrib (h2Exp 3) (S6.mk 0 2 19 2 0 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_23 : contrib (h2Exp 3) (S6.mk 0 3 10 6 1 8) 0 = [(S6.mk 1 0 0 5 1 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_24 : contrib (h2Exp 3) (S6.mk 0 3 10 12 1 2) 0 = [(S6.mk 1 0 0 11 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_25 : contrib (h2Exp 3) (S6.mk 0 3 12 6 3 4) 0 = [(S6.mk 1 0 2 5 3 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_26 : contrib (h2Exp 3) (S6.mk 0 3 16 6 1 2) 0 = [(S6.mk 1 0 6 5 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_27 : contrib (h2Exp 3) (S6.mk 0 4 11 4 6 3) 0 = [(S6.mk 1 1 1 3 6 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 4 2 3 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_28 : contrib (h2Exp 3) (S6.mk 0 4 13 4 2 5) 0 = [(S6.mk 1 1 3 3 2 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_29 : contrib (h2Exp 3) (S6.mk 0 4 17 4 0 3) 0 = [(S6.mk 1 1 7 3 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_30 : contrib (h2Exp 3) (S6.mk 0 5 10 2 3 8) 0 = [(S6.mk 1 2 0 1 3 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_31 : contrib (h2Exp 3) (S6.mk 0 5 12 2 5 4) 0 = [(S6.mk 1 2 2 1 5 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 3 1 0 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_32 : contrib (h2Exp 3) (S6.mk 0 5 14 2 1 6) 0 = [(S6.mk 1 2 4 1 1 4, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_33 : contrib (h2Exp 3) (S6.mk 0 5 16 2 3 2) 0 = [(S6.mk 1 2 6 1 3 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_34 : contrib (h2Exp 3) (S6.mk 0 6 9 6 0 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_35 : contrib (h2Exp 3) (S6.mk 0 6 9 6 6 1) 0 = [(S6.mk 1 6 0 5 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_36 : contrib (h2Exp 3) (S6.mk 0 6 9 12 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_37 : contrib (h2Exp 3) (S6.mk 0 6 11 6 2 3) 0 = [(S6.mk 1 3 1 5 2 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_38 : contrib (h2Exp 3) (S6.mk 0 7 10 4 5 2) 0 = [(S6.mk 1 4 0 3 5 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 7 1 3 0 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_39 : contrib (h2Exp 3) (S6.mk 0 7 12 4 1 4) 0 = [(S6.mk 1 4 2 3 1 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_40 : contrib (h2Exp 3) (S6.mk 0 8 11 2 4 3) 0 = [(S6.mk 1 5 1 1 4 1, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_41 : contrib (h2Exp 3) (S6.mk 0 8 13 2 0 5) 0 = [(S6.mk 1 5 3 1 0 3, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_42 : contrib (h2Exp 3) (S6.mk 0 12 9 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_43 : contrib (h2Exp 3) (S6.mk 1 0 12 7 0 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_44 : contrib (h2Exp 3) (S6.mk 1 0 12 7 6 2) 0 = [(S6.mk 2 0 3 6 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_45 : contrib (h2Exp 3) (S6.mk 1 0 14 7 2 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_46 : contrib (h2Exp 3) (S6.mk 1 0 18 7 0 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_47 : contrib (h2Exp 3) (S6.mk 1 1 13 5 5 3) 0 = [(S6.mk 2 1 4 4 0 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_48 : contrib (h2Exp 3) (S6.mk 1 1 15 5 1 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_49 : contrib (h2Exp 3) (S6.mk 1 2 12 3 2 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_50 : contrib (h2Exp 3) (S6.mk 1 2 12 9 2 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_51 : contrib (h2Exp 3) (S6.mk 1 2 14 3 4 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_52 : contrib (h2Exp 3) (S6.mk 1 2 18 3 2 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_53 : contrib (h2Exp 3) (S6.mk 1 3 7 1 7 9) 0 = [] := by rfl
lemma contrib_h2Exp3_0_54 : contrib (h2Exp 3) (S6.mk 1 3 7 1 13 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_55 : contrib (h2Exp 3) (S6.mk 1 3 7 7 7 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_56 : contrib (h2Exp 3) (S6.mk 1 3 9 1 3 11) 0 = [] := by rfl
lemma contrib_h2Exp3_0_57 : contrib (h2Exp 3) (S6.mk 1 3 9 1 9 5) 0 = [(S6.mk 2 3 0 0 4 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_58 : contrib (h2Exp 3) (S6.mk 1 3 9 7 3 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_59 : contrib (h2Exp 3) (S6.mk 1 3 11 1 5 7) 0 = [(S6.mk 2 0 1 0 5 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 3 2 0 0 6, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_60 : contrib (h2Exp 3) (S6.mk 1 3 11 1 11 1) 0 = [(S6.mk 2 3 2 0 6 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_61 : contrib (h2Exp 3) (S6.mk 1 3 11 7 5 1) 0 = [(S6.mk 2 3 2 6 0 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_62 : contrib (h2Exp 3) (S6.mk 1 3 13 1 1 9) 0 = [(S6.mk 2 0 3 0 1 7, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_63 : contrib (h2Exp 3) (S6.mk 1 3 13 1 7 3) 0 = [(S6.mk 2 0 3 0 7 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 3 4 0 2 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_64 : contrib (h2Exp 3) (S6.mk 1 3 13 7 1 3) 0 = [(S6.mk 2 0 3 6 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_65 : contrib (h2Exp 3) (S6.mk 1 3 15 1 3 5) 0 = [(S6.mk 2 0 5 0 3 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_66 : contrib (h2Exp 3) (S6.mk 1 3 17 1 5 1) 0 = [(S6.mk 2 3 8 0 0 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_67 : contrib (h2Exp 3) (S6.mk 1 4 8 5 6 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_68 : contrib (h2Exp 3) (S6.mk 1 4 10 5 2 6) 0 = [(S6.mk 2 1 0 4 2 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_69 : contrib (h2Exp 3) (S6.mk 1 4 12 5 4 2) 0 = [(S6.mk 2 1 2 4 4 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_70 : contrib (h2Exp 3) (S6.mk 1 5 7 3 3 9) 0 = [] := by rfl
lemma contrib_h2Exp3_0_71 : contrib (h2Exp 3) (S6.mk 1 5 7 3 9 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_72 : contrib (h2Exp 3) (S6.mk 1 5 7 9 3 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_73 : contrib (h2Exp 3) (S6.mk 1 5 9 3 5 5) 0 = [(S6.mk 2 5 0 2 0 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_74 : contrib (h2Exp 3) (S6.mk 1 5 11 3 1 7) 0 = [(S6.mk 2 2 1 2 1 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_75 : contrib (h2Exp 3) (S6.mk 1 5 11 3 7 1) 0 = [(S6.mk 2 5 2 2 2 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_76 : contrib (h2Exp 3) (S6.mk 1 5 11 9 1 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_77 : contrib (h2Exp 3) (S6.mk 1 5 13 3 3 3) 0 = [(S6.mk 2 2 3 2 3 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_78 : contrib (h2Exp 3) (S6.mk 1 5 17 3 1 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_79 : contrib (h2Exp 3) (S6.mk 1 6 6 1 6 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_80 : contrib (h2Exp 3) (S6.mk 1 6 6 1 12 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_81 : contrib (h2Exp 3) (S6.mk 1 6 6 7 6 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_82 : contrib (h2Exp 3) (S6.mk 1 6 8 1 2 10) 0 = [] := by rfl
lemma contrib_h2Exp3_0_83 : contrib (h2Exp 3) (S6.mk 1 6 8 1 8 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_84 : contrib (h2Exp 3) (S6.mk 1 6 8 7 2 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_85 : contrib (h2Exp 3) (S6.mk 1 6 10 1 4 6) 0 = [(S6.mk 2 3 0 0 4 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_86 : contrib (h2Exp 3) (S6.mk 1 6 10 1 10 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_87 : contrib (h2Exp 3) (S6.mk 1 6 10 7 4 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_88 : contrib (h2Exp 3) (S6.mk 1 6 12 1 6 2) 0 = [(S6.mk 2 3 2 0 6 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 6 3 0 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_89 : contrib (h2Exp 3) (S6.mk 1 6 14 1 2 4) 0 = [(S6.mk 2 3 4 0 2 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_90 : contrib (h2Exp 3) (S6.mk 1 7 7 5 5 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_91 : contrib (h2Exp 3) (S6.mk 1 7 9 5 1 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_92 : contrib (h2Exp 3) (S6.mk 1 7 11 5 3 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_93 : contrib (h2Exp 3) (S6.mk 1 8 6 3 2 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_94 : contrib (h2Exp 3) (S6.mk 1 8 6 3 8 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_95 : contrib (h2Exp 3) (S6.mk 1 8 6 9 2 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_96 : contrib (h2Exp 3) (S6.mk 1 8 8 3 4 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_97 : contrib (h2Exp 3) (S6.mk 1 8 10 3 6 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_98 : contrib (h2Exp 3) (S6.mk 1 8 12 3 2 2) 0 = [(S6.mk 2 5 2 2 2 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_99 : contrib (h2Exp 3) (S6.mk 1 9 7 1 1 9) 0 = [] := by rfl
lemma contrib_h2Exp3_0_100 : contrib (h2Exp 3) (S6.mk 1 9 9 1 3 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_101 : contrib (h2Exp 3) (S6.mk 1 9 11 1 5 1) 0 = [(S6.mk 2 9 2 0 0 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_102 : contrib (h2Exp 3) (S6.mk 1 9 13 1 1 3) 0 = [(S6.mk 2 6 3 0 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_103 : contrib (h2Exp 3) (S6.mk 1 10 6 5 4 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_104 : contrib (h2Exp 3) (S6.mk 1 10 10 5 2 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_105 : contrib (h2Exp 3) (S6.mk 1 11 7 3 3 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_106 : contrib (h2Exp 3) (S6.mk 1 11 11 3 1 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_107 : contrib (h2Exp 3) (S6.mk 1 12 8 1 2 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_108 : contrib (h2Exp 3) (S6.mk 1 14 6 3 2 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_109 : contrib (h2Exp 3) (S6.mk 2 0 9 2 6 9) 0 = [(S6.mk 3 0 0 1 1 8, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_110 : contrib (h2Exp 3) (S6.mk 2 0 9 8 6 3) 0 = [(S6.mk 3 0 0 7 1 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_111 : contrib (h2Exp 3) (S6.mk 2 0 11 2 2 11) 0 = [] := by rfl
lemma contrib_h2Exp3_0_112 : contrib (h2Exp 3) (S6.mk 2 0 11 8 2 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_113 : contrib (h2Exp 3) (S6.mk 2 0 13 2 4 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_114 : contrib (h2Exp 3) (S6.mk 2 0 13 2 10 1) 0 = [(S6.mk 3 0 4 1 5 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_115 : contrib (h2Exp 3) (S6.mk 2 0 15 2 6 3) 0 = [(S6.mk 3 0 6 1 1 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_116 : contrib (h2Exp 3) (S6.mk 2 0 17 2 2 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_117 : contrib (h2Exp 3) (S6.mk 2 1 12 6 1 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_118 : contrib (h2Exp 3) (S6.mk 2 1 14 6 3 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_119 : contrib (h2Exp 3) (S6.mk 2 2 9 4 2 9) 0 = [] := by rfl
lemma contrib_h2Exp3_0_120 : contrib (h2Exp 3) (S6.mk 2 2 9 4 8 3) 0 = [(S6.mk 1 1 3 3 2 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 2 0 3 3 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_121 : contrib (h2Exp 3) (S6.mk 2 2 9 10 2 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_122 : contrib (h2Exp 3) (S6.mk 2 2 11 4 4 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_123 : contrib (h2Exp 3) (S6.mk 2 2 13 4 6 1) 0 = [(S6.mk 1 1 7 3 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 2 4 3 1 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_124 : contrib (h2Exp 3) (S6.mk 2 2 15 4 2 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_125 : contrib (h2Exp 3) (S6.mk 2 3 8 2 5 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_126 : contrib (h2Exp 3) (S6.mk 2 3 8 2 11 2) 0 = [(S6.mk 1 2 2 1 5 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_127 : contrib (h2Exp 3) (S6.mk 2 3 8 8 5 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_128 : contrib (h2Exp 3) (S6.mk 2 3 10 2 1 10) 0 = [(S6.mk 3 0 0 1 1 8, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_129 : contrib (h2Exp 3) (S6.mk 2 3 10 2 7 4) 0 = [(S6.mk 1 2 4 1 1 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 0 0 1 7 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 1 1 2 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_130 : contrib (h2Exp 3) (S6.mk 2 3 12 2 3 6) 0 = [(S6.mk 3 0 2 1 3 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_131 : contrib (h2Exp 3) (S6.mk 2 3 14 2 5 2) 0 = [(S6.mk 3 0 4 1 5 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 5 1 0 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_132 : contrib (h2Exp 3) (S6.mk 2 3 16 2 1 4) 0 = [(S6.mk 3 0 6 1 1 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_133 : contrib (h2Exp 3) (S6.mk 2 4 7 6 2 7) 0 = [(S6.mk 1 0 0 5 1 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_134 : contrib (h2Exp 3) (S6.mk 2 4 7 6 8 1) 0 = [(S6.mk 1 0 0 5 7 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 3 1 5 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_135 : contrib (h2Exp 3) (S6.mk 2 4 9 6 4 3) 0 = [(S6.mk 1 0 2 5 3 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_136 : contrib (h2Exp 3) (S6.mk 2 4 13 6 2 1) 0 = [(S6.mk 1 0 6 5 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_137 : contrib (h2Exp 3) (S6.mk 2 5 8 4 7 2) 0 = [(S6.mk 1 1 1 3 6 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 4 2 3 1 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_138 : contrib (h2Exp 3) (S6.mk 2 5 14 4 1 2) 0 = [(S6.mk 1 1 7 3 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 2 4 3 1 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_139 : contrib (h2Exp 3) (S6.mk 2 6 7 2 10 1) 0 = [(S6.mk 1 2 0 1 9 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 1 1 4 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_140 : contrib (h2Exp 3) (S6.mk 2 6 7 8 4 1) 0 = [(S6.mk 1 2 0 7 3 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_141 : contrib (h2Exp 3) (S6.mk 2 6 9 2 6 3) 0 = [(S6.mk 1 2 2 1 5 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 3 1 0 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 6 0 1 1 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_142 : contrib (h2Exp 3) (S6.mk 2 6 11 2 2 5) 0 = [(S6.mk 1 2 4 1 1 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 1 1 2 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_143 : contrib (h2Exp 3) (S6.mk 2 6 13 2 4 1) 0 = [(S6.mk 1 2 6 1 3 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_144 : contrib (h2Exp 3) (S6.mk 2 7 6 6 1 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_145 : contrib (h2Exp 3) (S6.mk 2 7 6 6 7 0) 0 = [(S6.mk 1 6 0 5 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_146 : contrib (h2Exp 3) (S6.mk 2 7 6 12 1 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_147 : contrib (h2Exp 3) (S6.mk 2 7 8 6 3 2) 0 = [(S6.mk 1 3 1 5 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_148 : contrib (h2Exp 3) (S6.mk 2 9 6 2 3 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_149 : contrib (h2Exp 3) (S6.mk 2 9 6 2 9 0) 0 = [(S6.mk 1 8 0 1 3 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_150 : contrib (h2Exp 3) (S6.mk 2 9 6 8 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_151 : contrib (h2Exp 3) (S6.mk 2 9 8 2 5 2) 0 = [(S6.mk 1 5 1 1 4 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_152 : contrib (h2Exp 3) (S6.mk 2 9 12 2 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_153 : contrib (h2Exp 3) (S6.mk 2 10 7 6 2 1) 0 = [(S6.mk 1 6 0 5 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_154 : contrib (h2Exp 3) (S6.mk 2 11 6 4 5 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_155 : contrib (h2Exp 3) (S6.mk 2 11 8 4 1 2) 0 = [(S6.mk 1 7 1 3 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_156 : contrib (h2Exp 3) (S6.mk 2 12 7 2 4 1) 0 = [(S6.mk 1 8 0 1 3 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_157 : contrib (h2Exp 3) (S6.mk 2 15 6 2 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_158 : contrib (h2Exp 3) (S6.mk 3 0 12 3 6 4) 0 = [(S6.mk 4 0 3 2 1 3, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_159 : contrib (h2Exp 3) (S6.mk 3 1 9 1 1 13) 0 = [] := by rfl
lemma contrib_h2Exp3_0_160 : contrib (h2Exp 3) (S6.mk 3 1 9 1 7 7) 0 = [(S6.mk 2 0 3 0 1 7, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 0 0 2 6, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_161 : contrib (h2Exp 3) (S6.mk 3 1 9 1 13 1) 0 = [(S6.mk 2 0 3 0 7 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 0 0 8 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_162 : contrib (h2Exp 3) (S6.mk 3 1 9 7 1 7) 0 = [(S6.mk 1 0 0 5 1 6, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_163 : contrib (h2Exp 3) (S6.mk 3 1 9 7 7 1) 0 = [(S6.mk 2 0 3 6 1 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 0 0 5 7 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 0 6 2 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_164 : contrib (h2Exp 3) (S6.mk 3 1 9 13 1 1) 0 = [(S6.mk 1 0 0 11 1 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_165 : contrib (h2Exp 3) (S6.mk 3 1 15 1 7 1) 0 = [(S6.mk 2 0 9 0 1 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 6 0 2 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_166 : contrib (h2Exp 3) (S6.mk 3 3 11 3 5 3) 0 = [(S6.mk 1 2 2 1 5 2, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 1 2 5 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 3 2 2 0 2, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_167 : contrib (h2Exp 3) (S6.mk 3 3 15 3 3 1) 0 = [(S6.mk 1 2 6 1 3 0, 1, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_168 : contrib (h2Exp 3) (S6.mk 4 0 9 4 6 5) 0 = [(S6.mk 5 0 0 3 1 4, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_169 : contrib (h2Exp 3) (S6.mk 4 0 11 4 2 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_170 : contrib (h2Exp 3) (S6.mk 4 0 11 4 8 1) 0 = [(S6.mk 5 0 2 3 3 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_171 : contrib (h2Exp 3) (S6.mk 4 0 11 10 2 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_172 : contrib (h2Exp 3) (S6.mk 4 0 17 4 2 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_173 : contrib (h2Exp 3) (S6.mk 4 1 6 2 7 8) 0 = [(S6.mk 3 0 0 1 1 8, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_174 : contrib (h2Exp 3) (S6.mk 4 1 6 2 13 2) 0 = [(S6.mk 3 0 0 1 7 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_175 : contrib (h2Exp 3) (S6.mk 4 1 6 8 7 2) 0 = [(S6.mk 3 0 0 7 1 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_176 : contrib (h2Exp 3) (S6.mk 4 1 8 2 3 10) 0 = [] := by rfl
lemma contrib_h2Exp3_0_177 : contrib (h2Exp 3) (S6.mk 4 1 8 2 9 4) 0 = [(S6.mk 3 0 2 1 3 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_178 : contrib (h2Exp 3) (S6.mk 4 1 8 8 3 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_179 : contrib (h2Exp 3) (S6.mk 4 1 10 2 5 6) 0 = [(S6.mk 2 0 1 0 5 5, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 1 1 0 5, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_180 : contrib (h2Exp 3) (S6.mk 4 1 10 2 11 0) 0 = [(S6.mk 3 0 4 1 5 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_181 : contrib (h2Exp 3) (S6.mk 4 1 10 8 5 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_182 : contrib (h2Exp 3) (S6.mk 4 1 12 2 7 2) 0 = [(S6.mk 3 0 6 1 1 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 0 3 0 7 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 3 1 2 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_183 : contrib (h2Exp 3) (S6.mk 4 1 14 2 3 4) 0 = [(S6.mk 2 0 5 0 3 3, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_184 : contrib (h2Exp 3) (S6.mk 4 1 16 2 5 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_185 : contrib (h2Exp 3) (S6.mk 4 1 18 2 1 2) 0 = [(S6.mk 2 0 9 0 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_186 : contrib (h2Exp 3) (S6.mk 4 2 7 0 6 9) 0 = [] := by rfl
lemma contrib_h2Exp3_0_187 : contrib (h2Exp 3) (S6.mk 4 2 7 0 12 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_188 : contrib (h2Exp 3) (S6.mk 4 2 7 6 6 3) 0 = [(S6.mk 3 1 1 5 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_189 : contrib (h2Exp 3) (S6.mk 4 2 9 0 2 11) 0 = [] := by rfl
lemma contrib_h2Exp3_0_190 : contrib (h2Exp 3) (S6.mk 4 2 9 0 8 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_191 : contrib (h2Exp 3) (S6.mk 4 2 9 6 2 5) 0 = [(S6.mk 2 1 0 4 2 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_192 : contrib (h2Exp 3) (S6.mk 4 2 11 0 4 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_193 : contrib (h2Exp 3) (S6.mk 4 2 11 0 10 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_194 : contrib (h2Exp 3) (S6.mk 4 2 11 6 4 1) 0 = [(S6.mk 2 1 2 4 4 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_195 : contrib (h2Exp 3) (S6.mk 4 2 13 0 6 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_196 : contrib (h2Exp 3) (S6.mk 4 2 15 0 2 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_197 : contrib (h2Exp 3) (S6.mk 4 2 17 0 4 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_198 : contrib (h2Exp 3) (S6.mk 4 3 6 4 3 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_199 : contrib (h2Exp 3) (S6.mk 4 3 6 4 9 2) 0 = [(S6.mk 3 2 0 3 3 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_200 : contrib (h2Exp 3) (S6.mk 4 3 6 10 3 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_201 : contrib (h2Exp 3) (S6.mk 4 3 8 4 5 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_202 : contrib (h2Exp 3) (S6.mk 4 3 10 4 7 0) 0 = [(S6.mk 3 2 4 3 1 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_203 : contrib (h2Exp 3) (S6.mk 4 3 12 4 3 2) 0 = [(S6.mk 2 2 3 2 3 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 0 2 3 3 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_204 : contrib (h2Exp 3) (S6.mk 4 4 7 2 2 9) 0 = [(S6.mk 3 0 0 1 1 8, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_205 : contrib (h2Exp 3) (S6.mk 4 4 7 2 8 3) 0 = [(S6.mk 3 0 0 1 7 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 1 1 2 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_206 : contrib (h2Exp 3) (S6.mk 4 4 7 8 2 3) 0 = [(S6.mk 3 0 0 7 1 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_207 : contrib (h2Exp 3) (S6.mk 4 4 9 2 4 5) 0 = [(S6.mk 3 0 2 1 3 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 3 0 0 4 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_208 : contrib (h2Exp 3) (S6.mk 4 4 11 2 6 1) 0 = [(S6.mk 3 0 4 1 5 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 5 1 0 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 3 2 0 6 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 4 2 1 1 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_209 : contrib (h2Exp 3) (S6.mk 4 4 13 2 2 3) 0 = [(S6.mk 3 0 6 1 1 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 3 4 0 2 2, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 3 1 2 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_210 : contrib (h2Exp 3) (S6.mk 4 5 6 0 5 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_211 : contrib (h2Exp 3) (S6.mk 4 5 6 0 11 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_212 : contrib (h2Exp 3) (S6.mk 4 5 6 6 5 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_213 : contrib (h2Exp 3) (S6.mk 4 5 8 0 1 10) 0 = [] := by rfl
lemma contrib_h2Exp3_0_214 : contrib (h2Exp 3) (S6.mk 4 5 8 0 7 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_215 : contrib (h2Exp 3) (S6.mk 4 5 8 6 1 4) 0 = [(S6.mk 3 1 1 5 0 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_216 : contrib (h2Exp 3) (S6.mk 4 5 10 0 3 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_217 : contrib (h2Exp 3) (S6.mk 4 5 10 0 9 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_218 : contrib (h2Exp 3) (S6.mk 4 5 10 6 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_219 : contrib (h2Exp 3) (S6.mk 4 5 12 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_220 : contrib (h2Exp 3) (S6.mk 4 5 14 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_221 : contrib (h2Exp 3) (S6.mk 4 5 16 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_222 : contrib (h2Exp 3) (S6.mk 4 6 7 4 4 3) 0 = [(S6.mk 3 2 0 3 3 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_223 : contrib (h2Exp 3) (S6.mk 4 6 9 4 0 5) 0 = [(S6.mk 2 5 0 2 0 4, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_224 : contrib (h2Exp 3) (S6.mk 4 6 11 4 2 1) 0 = [(S6.mk 3 2 4 3 1 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 5 2 2 2 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_225 : contrib (h2Exp 3) (S6.mk 4 7 6 2 1 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_226 : contrib (h2Exp 3) (S6.mk 4 7 6 2 7 2) 0 = [(S6.mk 3 6 0 1 1 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_227 : contrib (h2Exp 3) (S6.mk 4 7 6 8 1 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_228 : contrib (h2Exp 3) (S6.mk 4 7 8 2 3 4) 0 = [(S6.mk 3 3 1 1 2 3, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_229 : contrib (h2Exp 3) (S6.mk 4 7 10 2 5 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_230 : contrib (h2Exp 3) (S6.mk 4 7 12 2 1 2) 0 = [(S6.mk 3 3 5 1 0 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 6 3 0 1 1, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 4 2 1 1 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_231 : contrib (h2Exp 3) (S6.mk 4 8 7 0 6 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_232 : contrib (h2Exp 3) (S6.mk 4 8 7 6 0 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_233 : contrib (h2Exp 3) (S6.mk 4 8 9 0 2 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_234 : contrib (h2Exp 3) (S6.mk 4 8 11 0 4 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_235 : contrib (h2Exp 3) (S6.mk 4 8 13 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_236 : contrib (h2Exp 3) (S6.mk 4 9 6 4 3 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_237 : contrib (h2Exp 3) (S6.mk 4 9 10 4 1 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_238 : contrib (h2Exp 3) (S6.mk 4 10 7 2 2 3) 0 = [(S6.mk 3 6 0 1 1 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_239 : contrib (h2Exp 3) (S6.mk 4 10 11 2 0 1) 0 = [(S6.mk 2 9 2 0 0 0, 2, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_240 : contrib (h2Exp 3) (S6.mk 4 11 6 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_241 : contrib (h2Exp 3) (S6.mk 4 11 8 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_242 : contrib (h2Exp 3) (S6.mk 4 11 10 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_243 : contrib (h2Exp 3) (S6.mk 4 13 6 2 1 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_244 : contrib (h2Exp 3) (S6.mk 4 14 7 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_245 : contrib (h2Exp 3) (S6.mk 5 0 10 5 4 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_246 : contrib (h2Exp 3) (S6.mk 5 0 12 5 0 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_247 : contrib (h2Exp 3) (S6.mk 5 0 14 5 2 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_248 : contrib (h2Exp 3) (S6.mk 5 1 7 3 5 7) 0 = [(S6.mk 1 1 1 3 0 7, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_249 : contrib (h2Exp 3) (S6.mk 5 1 7 3 11 1) 0 = [(S6.mk 1 1 1 3 6 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 0 1 2 5 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_250 : contrib (h2Exp 3) (S6.mk 5 1 7 9 5 1) 0 = [(S6.mk 1 1 1 9 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_251 : contrib (h2Exp 3) (S6.mk 5 1 9 3 1 9) 0 = [(S6.mk 3 0 0 1 1 8, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_252 : contrib (h2Exp 3) (S6.mk 5 1 9 3 7 3) 0 = [(S6.mk 1 1 3 3 2 3, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 0 3 2 1 3, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 0 0 1 7 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 1 0 2 2 2, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_253 : contrib (h2Exp 3) (S6.mk 5 1 9 9 1 3) 0 = [(S6.mk 3 0 0 7 1 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_254 : contrib (h2Exp 3) (S6.mk 5 1 11 3 3 5) 0 = [(S6.mk 3 0 2 1 3 4, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_255 : contrib (h2Exp 3) (S6.mk 5 1 13 3 5 1) 0 = [(S6.mk 1 1 7 3 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 0 4 1 5 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 1 4 2 0 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_256 : contrib (h2Exp 3) (S6.mk 5 1 15 3 1 3) 0 = [(S6.mk 3 0 6 1 1 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_257 : contrib (h2Exp 3) (S6.mk 5 2 6 7 2 6) 0 = [(S6.mk 1 0 0 5 1 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_258 : contrib (h2Exp 3) (S6.mk 5 2 6 13 2 0) 0 = [(S6.mk 1 0 0 11 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_259 : contrib (h2Exp 3) (S6.mk 5 2 8 1 4 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_260 : contrib (h2Exp 3) (S6.mk 5 2 8 1 10 2) 0 = [(S6.mk 1 2 2 1 5 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 2 0 4 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_261 : contrib (h2Exp 3) (S6.mk 5 2 8 7 4 2) 0 = [(S6.mk 1 0 2 5 3 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_262 : contrib (h2Exp 3) (S6.mk 5 2 10 1 0 10) 0 = [] := by rfl
lemma contrib_h2Exp3_0_263 : contrib (h2Exp 3) (S6.mk 5 2 10 1 6 4) 0 = [(S6.mk 1 2 4 1 1 4, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 4 0 0 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 2 1 0 1 3, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_264 : contrib (h2Exp 3) (S6.mk 5 2 10 7 0 4) 0 = [(S6.mk 3 1 1 5 0 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_265 : contrib (h2Exp 3) (S6.mk 5 2 12 1 2 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_266 : contrib (h2Exp 3) (S6.mk 5 2 12 7 2 0) 0 = [(S6.mk 1 0 6 5 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_267 : contrib (h2Exp 3) (S6.mk 5 2 14 1 4 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_268 : contrib (h2Exp 3) (S6.mk 5 2 16 1 0 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_269 : contrib (h2Exp 3) (S6.mk 5 3 7 5 1 7) 0 = [(S6.mk 1 0 0 5 1 6, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 1 1 3 0 7, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_270 : contrib (h2Exp 3) (S6.mk 5 3 7 5 7 1) 0 = [(S6.mk 1 0 0 5 7 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 3 1 5 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 1 1 3 6 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 2 1 4 1 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_271 : contrib (h2Exp 3) (S6.mk 5 3 7 11 1 1) 0 = [(S6.mk 1 0 0 11 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 1 1 9 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_272 : contrib (h2Exp 3) (S6.mk 5 3 9 5 3 3) 0 = [(S6.mk 1 0 2 5 3 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 1 3 3 2 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 2 0 3 3 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_273 : contrib (h2Exp 3) (S6.mk 5 3 13 5 1 1) 0 = [(S6.mk 1 0 6 5 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 1 7 3 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 2 4 3 1 0, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_274 : contrib (h2Exp 3) (S6.mk 5 4 6 3 4 6) 0 = [(S6.mk 1 2 0 1 3 6, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_275 : contrib (h2Exp 3) (S6.mk 5 4 6 3 10 0) 0 = [(S6.mk 1 4 0 3 5 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 2 0 1 9 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 3 0 2 4 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_276 : contrib (h2Exp 3) (S6.mk 5 4 6 9 4 0) 0 = [(S6.mk 1 2 0 7 3 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_277 : contrib (h2Exp 3) (S6.mk 5 4 8 3 6 2) 0 = [(S6.mk 1 1 1 3 6 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 4 2 3 1 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 2 2 1 5 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 1 2 5 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 3 2 2 0 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_278 : contrib (h2Exp 3) (S6.mk 5 4 10 3 2 4) 0 = [(S6.mk 1 1 3 3 2 3, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 2 4 1 1 4, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 0 3 2 1 3, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 1 1 2 3, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 1 0 2 2 2, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_279 : contrib (h2Exp 3) (S6.mk 5 4 12 3 4 0) 0 = [(S6.mk 1 2 6 1 3 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_280 : contrib (h2Exp 3) (S6.mk 5 4 14 3 0 2) 0 = [(S6.mk 1 1 7 3 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 5 1 0 1, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 1 4 2 0 0, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_281 : contrib (h2Exp 3) (S6.mk 5 5 7 1 3 7) 0 = [(S6.mk 1 2 0 1 3 6, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 0 0 2 6, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_282 : contrib (h2Exp 3) (S6.mk 5 5 7 1 9 1) 0 = [(S6.mk 1 2 0 1 9 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 1 1 4 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 0 0 8 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 4 1 0 3 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_283 : contrib (h2Exp 3) (S6.mk 5 5 7 7 3 1) 0 = [(S6.mk 1 2 0 7 3 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 3 1 5 2 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 0 6 2 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_284 : contrib (h2Exp 3) (S6.mk 5 5 9 1 5 3) 0 = [(S6.mk 1 2 2 1 5 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 3 1 0 3, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 2 0 4 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 5 0 0 0 2, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_285 : contrib (h2Exp 3) (S6.mk 5 5 11 1 1 5) 0 = [(S6.mk 1 2 4 1 1 4, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 4 0 0 4, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 2 1 0 1 3, 6, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_286 : contrib (h2Exp 3) (S6.mk 5 5 13 1 3 1) 0 = [(S6.mk 1 2 6 1 3 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 6 0 2 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_287 : contrib (h2Exp 3) (S6.mk 5 6 6 5 0 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_288 : contrib (h2Exp 3) (S6.mk 5 6 6 5 6 0) 0 = [(S6.mk 1 6 0 5 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 4 0 3 5 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 5 0 4 0 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_289 : contrib (h2Exp 3) (S6.mk 5 6 8 5 2 2) 0 = [(S6.mk 1 3 1 5 2 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 4 2 3 1 2, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 2 1 4 1 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_290 : contrib (h2Exp 3) (S6.mk 5 6 12 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_291 : contrib (h2Exp 3) (S6.mk 5 7 7 3 5 1) 0 = [(S6.mk 1 4 0 3 5 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 7 1 3 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 1 5 1 1 4 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 3 0 2 4 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_292 : contrib (h2Exp 3) (S6.mk 5 7 9 3 1 3) 0 = [(S6.mk 1 4 2 3 1 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 5 3 1 0 3, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 3 2 2 0 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 6 0 1 1 2, 3, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_293 : contrib (h2Exp 3) (S6.mk 5 8 6 1 2 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_294 : contrib (h2Exp 3) (S6.mk 5 8 6 1 8 0) 0 = [(S6.mk 1 8 0 1 3 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 7 0 0 2 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_295 : contrib (h2Exp 3) (S6.mk 5 8 6 7 2 0) 0 = [(S6.mk 1 6 0 5 1 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_296 : contrib (h2Exp 3) (S6.mk 5 8 8 1 4 2) 0 = [(S6.mk 1 5 1 1 4 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 4 1 0 3 1, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_297 : contrib (h2Exp 3) (S6.mk 5 8 12 1 2 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_298 : contrib (h2Exp 3) (S6.mk 5 9 7 5 1 1) 0 = [(S6.mk 1 6 0 5 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 1 7 1 3 0 1, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 5 0 4 0 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_299 : contrib (h2Exp 3) (S6.mk 5 10 6 3 4 0) 0 = [(S6.mk 1 8 0 1 3 0, 1, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_300 : contrib (h2Exp 3) (S6.mk 5 10 8 3 0 2) 0 = [(S6.mk 1 7 1 3 0 1, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_301 : contrib (h2Exp 3) (S6.mk 5 11 7 1 3 1) 0 = [(S6.mk 1 8 0 1 3 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 7 0 0 2 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_302 : contrib (h2Exp 3) (S6.mk 5 14 6 1 2 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_303 : contrib (h2Exp 3) (S6.mk 6 0 7 0 4 11) 0 = [] := by rfl
lemma contrib_h2Exp3_0_304 : contrib (h2Exp 3) (S6.mk 6 0 7 0 10 5) 0 = [(S6.mk 2 0 1 0 5 5, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_305 : contrib (h2Exp 3) (S6.mk 6 0 7 6 4 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_306 : contrib (h2Exp 3) (S6.mk 6 0 9 0 0 13) 0 = [] := by rfl
lemma contrib_h2Exp3_0_307 : contrib (h2Exp 3) (S6.mk 6 0 9 0 6 7) 0 = [(S6.mk 2 0 3 0 1 7, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_308 : contrib (h2Exp 3) (S6.mk 6 0 9 0 12 1) 0 = [(S6.mk 2 0 3 0 7 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_309 : contrib (h2Exp 3) (S6.mk 6 0 9 6 0 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_310 : contrib (h2Exp 3) (S6.mk 6 0 9 6 6 1) 0 = [(S6.mk 2 0 3 6 1 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 7 0 0 5 1 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_311 : contrib (h2Exp 3) (S6.mk 6 0 9 12 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_312 : contrib (h2Exp 3) (S6.mk 6 0 11 0 2 9) 0 = [] := by rfl
lemma contrib_h2Exp3_0_313 : contrib (h2Exp 3) (S6.mk 6 0 11 0 8 3) 0 = [(S6.mk 2 0 5 0 3 3, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_314 : contrib (h2Exp 3) (S6.mk 6 0 11 6 2 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_315 : contrib (h2Exp 3) (S6.mk 6 0 13 0 4 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_316 : contrib (h2Exp 3) (S6.mk 6 0 15 0 0 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_317 : contrib (h2Exp 3) (S6.mk 6 0 15 0 6 1) 0 = [(S6.mk 2 0 9 0 1 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_318 : contrib (h2Exp 3) (S6.mk 6 0 15 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_319 : contrib (h2Exp 3) (S6.mk 6 0 17 0 2 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_320 : contrib (h2Exp 3) (S6.mk 6 0 21 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_321 : contrib (h2Exp 3) (S6.mk 6 1 6 4 7 4) 0 = [(S6.mk 2 1 0 4 2 4, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 0 0 3 1 4, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_322 : contrib (h2Exp 3) (S6.mk 6 1 8 4 3 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_323 : contrib (h2Exp 3) (S6.mk 6 1 8 4 9 0) 0 = [(S6.mk 2 1 2 4 4 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 5 0 2 3 3 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_324 : contrib (h2Exp 3) (S6.mk 6 1 8 10 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_325 : contrib (h2Exp 3) (S6.mk 6 1 10 4 5 2) 0 = [(S6.mk 2 1 4 4 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 0 1 2 5 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 1 1 3 0 1, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_326 : contrib (h2Exp 3) (S6.mk 6 1 12 4 1 4) 0 = [(S6.mk 4 0 3 2 1 3, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_327 : contrib (h2Exp 3) (S6.mk 6 1 14 4 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_328 : contrib (h2Exp 3) (S6.mk 6 2 9 2 2 7) 0 = [(S6.mk 2 0 3 0 1 7, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 0 0 2 6, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_329 : contrib (h2Exp 3) (S6.mk 6 2 9 2 8 1) 0 = [(S6.mk 2 2 3 2 3 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 2 0 3 0 7 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 3 1 2 1, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 0 0 8 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 2 0 1 3 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_330 : contrib (h2Exp 3) (S6.mk 6 2 9 8 2 1) 0 = [(S6.mk 2 0 3 6 1 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 0 6 2 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_331 : contrib (h2Exp 3) (S6.mk 6 2 15 2 2 1) 0 = [(S6.mk 2 0 9 0 1 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 6 0 2 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_332 : contrib (h2Exp 3) (S6.mk 6 3 10 0 1 8) 0 = [(S6.mk 2 0 3 0 1 7, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_333 : contrib (h2Exp 3) (S6.mk 6 3 10 6 1 2) 0 = [(S6.mk 2 0 3 6 1 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 1 4 4 0 2, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 2 1 4 1 1, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 0 0 5 1 0, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_334 : contrib (h2Exp 3) (S6.mk 6 3 16 0 1 2) 0 = [(S6.mk 2 0 9 0 1 1, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_335 : contrib (h2Exp 3) (S6.mk 6 4 11 4 0 3) 0 = [(S6.mk 2 1 4 4 0 2, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 3 2 2 0 2, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 1 1 3 0 1, 7, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_336 : contrib (h2Exp 3) (S6.mk 6 5 8 2 1 6) 0 = [(S6.mk 2 2 1 2 1 5, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 3 2 0 0 6, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 1 1 0 5, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_337 : contrib (h2Exp 3) (S6.mk 6 5 8 8 1 0) 0 = [(S6.mk 2 3 2 6 0 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_338 : contrib (h2Exp 3) (S6.mk 6 5 14 2 1 0) 0 = [(S6.mk 2 3 8 0 0 0, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_339 : contrib (h2Exp 3) (S6.mk 6 6 9 0 0 7) 0 = [(S6.mk 2 3 2 0 0 6, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_340 : contrib (h2Exp 3) (S6.mk 6 6 9 6 0 1) 0 = [(S6.mk 2 3 2 6 0 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 5 0 4 0 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_341 : contrib (h2Exp 3) (S6.mk 6 8 9 2 2 1) 0 = [(S6.mk 2 5 2 2 2 0, 2, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 2 6 3 0 1 1, 2, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 4 2 1 1 0, 5, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 7 0 0 2 0, 4, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_342 : contrib (h2Exp 3) (S6.mk 7 0 6 1 6 8) 0 = [(S6.mk 3 0 0 1 1 8, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_343 : contrib (h2Exp 3) (S6.mk 7 0 6 1 12 2) 0 = [(S6.mk 3 0 0 1 7 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_344 : contrib (h2Exp 3) (S6.mk 7 0 6 7 6 2) 0 = [(S6.mk 3 0 0 7 1 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_345 : contrib (h2Exp 3) (S6.mk 7 0 8 1 2 10) 0 = [] := by rfl
lemma contrib_h2Exp3_0_346 : contrib (h2Exp 3) (S6.mk 7 0 8 1 8 4) 0 = [(S6.mk 3 0 2 1 3 4, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_347 : contrib (h2Exp 3) (S6.mk 7 0 8 7 2 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_348 : contrib (h2Exp 3) (S6.mk 7 0 10 1 4 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_349 : contrib (h2Exp 3) (S6.mk 7 0 10 1 10 0) 0 = [(S6.mk 3 0 4 1 5 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_350 : contrib (h2Exp 3) (S6.mk 7 0 10 7 4 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_351 : contrib (h2Exp 3) (S6.mk 7 0 12 1 0 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_352 : contrib (h2Exp 3) (S6.mk 7 0 12 1 6 2) 0 = [(S6.mk 3 0 6 1 1 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 8 0 3 0 1 1, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_353 : contrib (h2Exp 3) (S6.mk 7 0 12 7 0 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_354 : contrib (h2Exp 3) (S6.mk 7 0 14 1 2 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_355 : contrib (h2Exp 3) (S6.mk 7 0 16 1 4 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_356 : contrib (h2Exp 3) (S6.mk 7 1 9 5 1 5) 0 = [(S6.mk 5 0 0 3 1 4, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_357 : contrib (h2Exp 3) (S6.mk 7 1 11 5 3 1) 0 = [(S6.mk 5 0 2 3 3 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_358 : contrib (h2Exp 3) (S6.mk 7 2 6 3 2 8) 0 = [(S6.mk 3 0 0 1 1 8, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_359 : contrib (h2Exp 3) (S6.mk 7 2 6 3 8 2) 0 = [(S6.mk 3 2 0 3 3 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 0 0 1 7 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 1 0 2 2 2, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_360 : contrib (h2Exp 3) (S6.mk 7 2 6 9 2 2) 0 = [(S6.mk 3 0 0 7 1 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_361 : contrib (h2Exp 3) (S6.mk 7 2 8 3 4 4) 0 = [(S6.mk 3 0 2 1 3 4, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_362 : contrib (h2Exp 3) (S6.mk 7 2 10 3 6 0) 0 = [(S6.mk 3 2 4 3 1 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 3 0 4 1 5 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 1 4 2 0 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_363 : contrib (h2Exp 3) (S6.mk 7 2 12 3 2 2) 0 = [(S6.mk 3 0 6 1 1 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 1 3 1 2 1, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_364 : contrib (h2Exp 3) (S6.mk 7 3 7 1 1 9) 0 = [(S6.mk 3 0 0 1 1 8, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_365 : contrib (h2Exp 3) (S6.mk 7 3 9 1 3 5) 0 = [(S6.mk 3 0 2 1 3 4, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_366 : contrib (h2Exp 3) (S6.mk 7 3 11 1 5 1) 0 = [(S6.mk 3 0 4 1 5 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 5 1 0 1, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 8 3 2 0 0 0, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_367 : contrib (h2Exp 3) (S6.mk 7 3 13 1 1 3) 0 = [(S6.mk 3 0 6 1 1 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 0 3 0 1 1, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_368 : contrib (h2Exp 3) (S6.mk 7 4 6 5 4 2) 0 = [(S6.mk 3 2 0 3 3 2, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_369 : contrib (h2Exp 3) (S6.mk 7 4 10 5 2 0) 0 = [(S6.mk 3 2 4 3 1 0, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_370 : contrib (h2Exp 3) (S6.mk 7 5 11 3 1 1) 0 = [(S6.mk 3 2 4 3 1 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 3 3 5 1 0 1, 3, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 1 4 2 0 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 5 4 2 1 1 0, 5, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_371 : contrib (h2Exp 3) (S6.mk 7 6 6 1 6 2) 0 = [(S6.mk 3 6 0 1 1 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 6 5 0 0 0 2, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_372 : contrib (h2Exp 3) (S6.mk 7 6 8 1 2 4) 0 = [(S6.mk 3 3 1 1 2 3, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 2 1 0 1 3, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_373 : contrib (h2Exp 3) (S6.mk 8 0 7 2 4 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_374 : contrib (h2Exp 3) (S6.mk 8 0 7 2 10 1) 0 = [(S6.mk 4 0 1 2 5 1, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_375 : contrib (h2Exp 3) (S6.mk 8 0 7 8 4 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_376 : contrib (h2Exp 3) (S6.mk 8 1 6 6 1 6) 0 = [(S6.mk 1 0 0 5 1 6, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_377 : contrib (h2Exp 3) (S6.mk 8 1 6 6 7 0) 0 = [(S6.mk 1 0 0 5 7 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 0 6 2 0, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 7 0 0 5 1 0, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_378 : contrib (h2Exp 3) (S6.mk 8 1 6 12 1 0) 0 = [(S6.mk 1 0 0 11 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_379 : contrib (h2Exp 3) (S6.mk 8 1 8 6 3 2) 0 = [(S6.mk 1 0 2 5 3 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_380 : contrib (h2Exp 3) (S6.mk 8 1 12 6 1 0) 0 = [(S6.mk 1 0 6 5 1 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_381 : contrib (h2Exp 3) (S6.mk 8 3 6 2 3 6) 0 = [(S6.mk 1 2 0 1 3 6, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 0 0 2 6, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_382 : contrib (h2Exp 3) (S6.mk 8 3 6 2 9 0) 0 = [(S6.mk 1 2 0 1 9 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 3 0 2 4 0, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 1 0 0 8 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 2 0 1 3 0, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_383 : contrib (h2Exp 3) (S6.mk 8 3 6 8 3 0) 0 = [(S6.mk 1 2 0 7 3 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 1 0 6 2 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_384 : contrib (h2Exp 3) (S6.mk 8 5 6 4 5 0) 0 = [(S6.mk 1 4 0 3 5 0, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 5 0 4 0 0, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 4 3 0 2 4 0, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_385 : contrib (h2Exp 3) (S6.mk 8 5 8 4 1 2) 0 = [(S6.mk 1 4 2 3 1 2, 1, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 2 1 4 1 1, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 4 3 2 2 0 2, 4, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 1 1 3 0 1, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_386 : contrib (h2Exp 3) (S6.mk 10 0 7 4 4 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_387 : contrib (h2Exp 3) (S6.mk 10 0 9 4 0 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_388 : contrib (h2Exp 3) (S6.mk 10 0 11 4 2 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_389 : contrib (h2Exp 3) (S6.mk 10 1 6 2 1 8) 0 = [(S6.mk 3 0 0 1 1 8, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_390 : contrib (h2Exp 3) (S6.mk 10 1 6 2 7 2) 0 = [(S6.mk 3 0 0 1 7 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 1 0 2 2 2, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 9 0 0 1 1 2, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_391 : contrib (h2Exp 3) (S6.mk 10 1 6 8 1 2) 0 = [(S6.mk 3 0 0 7 1 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_392 : contrib (h2Exp 3) (S6.mk 10 1 8 2 3 4) 0 = [(S6.mk 3 0 2 1 3 4, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_393 : contrib (h2Exp 3) (S6.mk 10 1 10 2 5 0) 0 = [(S6.mk 3 0 4 1 5 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 1 4 2 0 0, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_394 : contrib (h2Exp 3) (S6.mk 10 1 12 2 1 2) 0 = [(S6.mk 3 0 6 1 1 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 0 3 0 1 1, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_395 : contrib (h2Exp 3) (S6.mk 10 2 7 0 0 9) 0 = [] := by rfl
lemma contrib_h2Exp3_0_396 : contrib (h2Exp 3) (S6.mk 10 2 7 0 6 3) 0 = [(S6.mk 6 2 1 0 1 3, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_397 : contrib (h2Exp 3) (S6.mk 10 2 7 6 0 3) 0 = [(S6.mk 3 1 1 5 0 3, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_398 : contrib (h2Exp 3) (S6.mk 10 2 9 0 2 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_399 : contrib (h2Exp 3) (S6.mk 10 2 11 0 4 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_400 : contrib (h2Exp 3) (S6.mk 10 3 6 4 3 2) 0 = [(S6.mk 3 2 0 3 3 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 1 0 2 2 2, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_401 : contrib (h2Exp 3) (S6.mk 10 3 10 4 1 0) 0 = [(S6.mk 3 2 4 3 1 0, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 1 4 2 0 0, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_402 : contrib (h2Exp 3) (S6.mk 10 4 7 2 2 3) 0 = [(S6.mk 3 3 1 1 2 3, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 1 0 2 2 2, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 2 1 0 1 3, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 9 0 0 1 1 2, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_403 : contrib (h2Exp 3) (S6.mk 10 4 11 2 0 1) 0 = [(S6.mk 3 3 5 1 0 1, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 1 4 2 0 0, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 3 2 0 0 0, 8, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_404 : contrib (h2Exp 3) (S6.mk 10 5 6 0 5 2) 0 = [(S6.mk 6 5 0 0 0 2, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_405 : contrib (h2Exp 3) (S6.mk 10 5 8 0 1 4) 0 = [(S6.mk 6 2 1 0 1 3, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_406 : contrib (h2Exp 3) (S6.mk 10 5 10 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_407 : contrib (h2Exp 3) (S6.mk 10 7 6 2 1 2) 0 = [(S6.mk 3 6 0 1 1 2, 3, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 6 5 0 0 0 2, 6, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_408 : contrib (h2Exp 3) (S6.mk 10 8 7 0 0 3) 0 = [(S6.mk 6 5 0 0 0 2, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_409 : contrib (h2Exp 3) (S6.mk 11 0 6 5 0 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_410 : contrib (h2Exp 3) (S6.mk 11 0 6 5 6 0) 0 = [(S6.mk 7 0 0 5 1 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_411 : contrib (h2Exp 3) (S6.mk 11 0 6 11 0 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_412 : contrib (h2Exp 3) (S6.mk 11 1 7 3 5 1) 0 = [(S6.mk 4 0 1 2 5 1, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 1 1 3 0 1, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_413 : contrib (h2Exp 3) (S6.mk 11 1 9 3 1 3) 0 = [(S6.mk 4 0 3 2 1 3, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 9 0 0 1 1 2, 9, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_414 : contrib (h2Exp 3) (S6.mk 11 2 6 1 2 6) 0 = [(S6.mk 4 1 0 0 2 6, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_415 : contrib (h2Exp 3) (S6.mk 11 2 6 1 8 0) 0 = [(S6.mk 4 1 0 0 8 0, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 2 0 1 3 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ)))), (S6.mk 10 1 0 0 2 0, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_416 : contrib (h2Exp 3) (S6.mk 11 2 6 7 2 0) 0 = [(S6.mk 4 1 0 6 2 0, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 0 0 5 1 0, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_417 : contrib (h2Exp 3) (S6.mk 11 2 8 1 4 2) 0 = [(S6.mk 4 1 2 0 4 2, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_418 : contrib (h2Exp 3) (S6.mk 11 2 10 1 0 4) 0 = [(S6.mk 4 1 4 0 0 4, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_419 : contrib (h2Exp 3) (S6.mk 11 2 12 1 2 0) 0 = [(S6.mk 4 1 6 0 2 0, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_420 : contrib (h2Exp 3) (S6.mk 11 3 7 5 1 1) 0 = [(S6.mk 4 2 1 4 1 1, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 0 0 5 1 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 1 1 3 0 1, 7, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_421 : contrib (h2Exp 3) (S6.mk 11 4 8 3 0 2) 0 = [(S6.mk 4 3 2 2 0 2, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 1 1 3 0 1, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_422 : contrib (h2Exp 3) (S6.mk 11 5 7 1 3 1) 0 = [(S6.mk 4 4 1 0 3 1, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 7 2 0 1 3 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 10 1 0 0 2 0, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_423 : contrib (h2Exp 3) (S6.mk 11 6 6 5 0 0) 0 = [(S6.mk 4 5 0 4 0 0, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_424 : contrib (h2Exp 3) (S6.mk 11 8 6 1 2 0) 0 = [(S6.mk 4 7 0 0 2 0, 4, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_425 : contrib (h2Exp 3) (S6.mk 12 0 1 0 4 11) 0 = [] := by rfl
lemma contrib_h2Exp3_0_426 : contrib (h2Exp 3) (S6.mk 12 0 1 0 10 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_427 : contrib (h2Exp 3) (S6.mk 12 0 1 6 4 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_428 : contrib (h2Exp 3) (S6.mk 12 0 3 0 0 13) 0 = [] := by rfl
lemma contrib_h2Exp3_0_429 : contrib (h2Exp 3) (S6.mk 12 0 3 0 6 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_430 : contrib (h2Exp 3) (S6.mk 12 0 3 0 12 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_431 : contrib (h2Exp 3) (S6.mk 12 0 3 6 0 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_432 : contrib (h2Exp 3) (S6.mk 12 0 3 6 6 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_433 : contrib (h2Exp 3) (S6.mk 12 0 3 12 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_434 : contrib (h2Exp 3) (S6.mk 12 0 5 0 2 9) 0 = [] := by rfl
lemma contrib_h2Exp3_0_435 : contrib (h2Exp 3) (S6.mk 12 0 5 0 8 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_436 : contrib (h2Exp 3) (S6.mk 12 0 5 6 2 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_437 : contrib (h2Exp 3) (S6.mk 12 0 7 0 4 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_438 : contrib (h2Exp 3) (S6.mk 12 0 9 0 0 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_439 : contrib (h2Exp 3) (S6.mk 12 0 9 0 6 1) 0 = [(S6.mk 8 0 3 0 1 1, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_440 : contrib (h2Exp 3) (S6.mk 12 0 9 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_441 : contrib (h2Exp 3) (S6.mk 12 0 11 0 2 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_442 : contrib (h2Exp 3) (S6.mk 12 0 15 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_443 : contrib (h2Exp 3) (S6.mk 12 1 0 4 1 10) 0 = [] := by rfl
lemma contrib_h2Exp3_0_444 : contrib (h2Exp 3) (S6.mk 12 1 0 4 7 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_445 : contrib (h2Exp 3) (S6.mk 12 1 2 4 3 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_446 : contrib (h2Exp 3) (S6.mk 12 1 2 4 9 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_447 : contrib (h2Exp 3) (S6.mk 12 1 2 10 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_448 : contrib (h2Exp 3) (S6.mk 12 1 4 4 5 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_449 : contrib (h2Exp 3) (S6.mk 12 1 6 4 1 4) 0 = [(S6.mk 5 0 0 3 1 4, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_450 : contrib (h2Exp 3) (S6.mk 12 1 8 4 3 0) 0 = [(S6.mk 5 0 2 3 3 0, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_451 : contrib (h2Exp 3) (S6.mk 12 2 1 2 0 11) 0 = [] := by rfl
lemma contrib_h2Exp3_0_452 : contrib (h2Exp 3) (S6.mk 12 2 3 2 2 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_453 : contrib (h2Exp 3) (S6.mk 12 2 3 2 8 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_454 : contrib (h2Exp 3) (S6.mk 12 2 3 8 2 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_455 : contrib (h2Exp 3) (S6.mk 12 2 5 2 4 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_456 : contrib (h2Exp 3) (S6.mk 12 2 9 2 2 1) 0 = [(S6.mk 5 1 3 1 2 1, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 0 3 0 1 1, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 10 1 0 0 2 0, 10, ((((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_457 : contrib (h2Exp 3) (S6.mk 12 3 0 0 3 10) 0 = [] := by rfl
lemma contrib_h2Exp3_0_458 : contrib (h2Exp 3) (S6.mk 12 3 0 0 9 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_459 : contrib (h2Exp 3) (S6.mk 12 3 0 6 3 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_460 : contrib (h2Exp 3) (S6.mk 12 3 2 0 5 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_461 : contrib (h2Exp 3) (S6.mk 12 3 2 0 11 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_462 : contrib (h2Exp 3) (S6.mk 12 3 2 6 5 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_463 : contrib (h2Exp 3) (S6.mk 12 3 4 0 1 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_464 : contrib (h2Exp 3) (S6.mk 12 3 4 0 7 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_465 : contrib (h2Exp 3) (S6.mk 12 3 4 6 1 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_466 : contrib (h2Exp 3) (S6.mk 12 3 6 0 3 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_467 : contrib (h2Exp 3) (S6.mk 12 3 8 0 5 0) 0 = [(S6.mk 8 3 2 0 0 0, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_468 : contrib (h2Exp 3) (S6.mk 12 3 10 0 1 2) 0 = [(S6.mk 8 0 3 0 1 1, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_469 : contrib (h2Exp 3) (S6.mk 12 4 1 4 2 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_470 : contrib (h2Exp 3) (S6.mk 12 4 3 4 4 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_471 : contrib (h2Exp 3) (S6.mk 12 4 5 4 0 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_472 : contrib (h2Exp 3) (S6.mk 12 5 0 2 5 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_473 : contrib (h2Exp 3) (S6.mk 12 5 2 2 1 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_474 : contrib (h2Exp 3) (S6.mk 12 5 2 2 7 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_475 : contrib (h2Exp 3) (S6.mk 12 5 2 8 1 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_476 : contrib (h2Exp 3) (S6.mk 12 5 4 2 3 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_477 : contrib (h2Exp 3) (S6.mk 12 5 8 2 1 0) 0 = [(S6.mk 5 4 2 1 1 0, 5, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 8 3 2 0 0 0, 8, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_478 : contrib (h2Exp 3) (S6.mk 12 6 1 0 4 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_479 : contrib (h2Exp 3) (S6.mk 12 6 3 0 0 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_480 : contrib (h2Exp 3) (S6.mk 12 6 3 0 6 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_481 : contrib (h2Exp 3) (S6.mk 12 6 3 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_482 : contrib (h2Exp 3) (S6.mk 12 6 5 0 2 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_483 : contrib (h2Exp 3) (S6.mk 12 6 9 0 0 1) 0 = [(S6.mk 8 3 2 0 0 0, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_484 : contrib (h2Exp 3) (S6.mk 12 7 0 4 1 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_485 : contrib (h2Exp 3) (S6.mk 12 7 2 4 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_486 : contrib (h2Exp 3) (S6.mk 12 8 1 2 0 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_487 : contrib (h2Exp 3) (S6.mk 12 8 3 2 2 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_488 : contrib (h2Exp 3) (S6.mk 12 9 0 0 3 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_489 : contrib (h2Exp 3) (S6.mk 12 9 2 0 5 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_490 : contrib (h2Exp 3) (S6.mk 12 9 4 0 1 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_491 : contrib (h2Exp 3) (S6.mk 12 11 2 2 1 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_492 : contrib (h2Exp 3) (S6.mk 12 12 3 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_493 : contrib (h2Exp 3) (S6.mk 13 0 0 1 6 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_494 : contrib (h2Exp 3) (S6.mk 13 0 0 1 12 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_495 : contrib (h2Exp 3) (S6.mk 13 0 0 7 0 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_496 : contrib (h2Exp 3) (S6.mk 13 0 0 7 6 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_497 : contrib (h2Exp 3) (S6.mk 13 0 2 1 2 10) 0 = [] := by rfl
lemma contrib_h2Exp3_0_498 : contrib (h2Exp 3) (S6.mk 13 0 2 1 8 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_499 : contrib (h2Exp 3) (S6.mk 13 0 2 7 2 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_500 : contrib (h2Exp 3) (S6.mk 13 0 4 1 4 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_501 : contrib (h2Exp 3) (S6.mk 13 0 4 1 10 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_502 : contrib (h2Exp 3) (S6.mk 13 0 4 7 4 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_503 : contrib (h2Exp 3) (S6.mk 13 0 6 1 0 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_504 : contrib (h2Exp 3) (S6.mk 13 0 6 1 6 2) 0 = [(S6.mk 9 0 0 1 1 2, 9, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_505 : contrib (h2Exp 3) (S6.mk 13 0 6 7 0 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_506 : contrib (h2Exp 3) (S6.mk 13 0 8 1 2 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_507 : contrib (h2Exp 3) (S6.mk 13 0 10 1 4 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_508 : contrib (h2Exp 3) (S6.mk 13 0 12 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_509 : contrib (h2Exp 3) (S6.mk 13 1 1 5 5 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_510 : contrib (h2Exp 3) (S6.mk 13 1 3 5 1 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_511 : contrib (h2Exp 3) (S6.mk 13 1 5 5 3 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_512 : contrib (h2Exp 3) (S6.mk 13 2 0 3 2 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_513 : contrib (h2Exp 3) (S6.mk 13 2 0 3 8 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_514 : contrib (h2Exp 3) (S6.mk 13 2 0 9 2 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_515 : contrib (h2Exp 3) (S6.mk 13 2 2 3 4 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_516 : contrib (h2Exp 3) (S6.mk 13 2 4 3 0 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_517 : contrib (h2Exp 3) (S6.mk 13 2 4 3 6 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_518 : contrib (h2Exp 3) (S6.mk 13 2 4 9 0 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_519 : contrib (h2Exp 3) (S6.mk 13 2 6 3 2 2) 0 = [(S6.mk 6 1 0 2 2 2, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 9 0 0 1 1 2, 9, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_520 : contrib (h2Exp 3) (S6.mk 13 2 10 3 0 0) 0 = [(S6.mk 6 1 4 2 0 0, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_521 : contrib (h2Exp 3) (S6.mk 13 3 1 1 1 9) 0 = [] := by rfl
lemma contrib_h2Exp3_0_522 : contrib (h2Exp 3) (S6.mk 13 3 1 1 7 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_523 : contrib (h2Exp 3) (S6.mk 13 3 1 7 1 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_524 : contrib (h2Exp 3) (S6.mk 13 3 3 1 3 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_525 : contrib (h2Exp 3) (S6.mk 13 3 5 1 5 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_526 : contrib (h2Exp 3) (S6.mk 13 3 7 1 1 3) 0 = [(S6.mk 6 2 1 0 1 3, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 9 0 0 1 1 2, 9, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_527 : contrib (h2Exp 3) (S6.mk 13 4 0 5 4 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_528 : contrib (h2Exp 3) (S6.mk 13 4 2 5 0 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_529 : contrib (h2Exp 3) (S6.mk 13 4 4 5 2 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_530 : contrib (h2Exp 3) (S6.mk 13 5 1 3 3 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_531 : contrib (h2Exp 3) (S6.mk 13 5 5 3 1 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_532 : contrib (h2Exp 3) (S6.mk 13 6 0 1 0 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_533 : contrib (h2Exp 3) (S6.mk 13 6 0 1 6 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_534 : contrib (h2Exp 3) (S6.mk 13 6 0 7 0 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_535 : contrib (h2Exp 3) (S6.mk 13 6 2 1 2 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_536 : contrib (h2Exp 3) (S6.mk 13 6 4 1 4 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_537 : contrib (h2Exp 3) (S6.mk 13 6 6 1 0 2) 0 = [(S6.mk 6 5 0 0 0 2, 6, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_538 : contrib (h2Exp 3) (S6.mk 13 8 0 3 2 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_539 : contrib (h2Exp 3) (S6.mk 13 8 4 3 0 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_540 : contrib (h2Exp 3) (S6.mk 13 9 1 1 1 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_541 : contrib (h2Exp 3) (S6.mk 13 12 0 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_542 : contrib (h2Exp 3) (S6.mk 14 0 1 2 4 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_543 : contrib (h2Exp 3) (S6.mk 14 0 1 2 10 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_544 : contrib (h2Exp 3) (S6.mk 14 0 1 8 4 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_545 : contrib (h2Exp 3) (S6.mk 14 0 3 2 0 9) 0 = [] := by rfl
lemma contrib_h2Exp3_0_546 : contrib (h2Exp 3) (S6.mk 14 0 3 2 6 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_547 : contrib (h2Exp 3) (S6.mk 14 0 3 8 0 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_548 : contrib (h2Exp 3) (S6.mk 14 0 5 2 2 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_549 : contrib (h2Exp 3) (S6.mk 14 0 7 2 4 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_550 : contrib (h2Exp 3) (S6.mk 14 0 9 2 0 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_551 : contrib (h2Exp 3) (S6.mk 14 1 0 0 1 12) 0 = [] := by rfl
lemma contrib_h2Exp3_0_552 : contrib (h2Exp 3) (S6.mk 14 1 0 0 7 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_553 : contrib (h2Exp 3) (S6.mk 14 1 0 0 13 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_554 : contrib (h2Exp 3) (S6.mk 14 1 0 6 1 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_555 : contrib (h2Exp 3) (S6.mk 14 1 0 6 7 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_556 : contrib (h2Exp 3) (S6.mk 14 1 0 12 1 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_557 : contrib (h2Exp 3) (S6.mk 14 1 2 0 3 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_558 : contrib (h2Exp 3) (S6.mk 14 1 2 0 9 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_559 : contrib (h2Exp 3) (S6.mk 14 1 2 6 3 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_560 : contrib (h2Exp 3) (S6.mk 14 1 4 0 5 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_561 : contrib (h2Exp 3) (S6.mk 14 1 6 0 1 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_562 : contrib (h2Exp 3) (S6.mk 14 1 6 0 7 0) 0 = [(S6.mk 10 1 0 0 2 0, 10, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 : ℂ) * (6 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_563 : contrib (h2Exp 3) (S6.mk 14 1 6 6 1 0) 0 = [(S6.mk 7 0 0 5 1 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_564 : contrib (h2Exp 3) (S6.mk 14 1 8 0 3 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_565 : contrib (h2Exp 3) (S6.mk 14 1 12 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_566 : contrib (h2Exp 3) (S6.mk 14 2 1 4 0 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_567 : contrib (h2Exp 3) (S6.mk 14 2 1 4 6 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_568 : contrib (h2Exp 3) (S6.mk 14 2 1 10 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_569 : contrib (h2Exp 3) (S6.mk 14 2 3 4 2 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_570 : contrib (h2Exp 3) (S6.mk 14 2 7 4 0 1) 0 = [(S6.mk 7 1 1 3 0 1, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_571 : contrib (h2Exp 3) (S6.mk 14 3 0 2 3 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_572 : contrib (h2Exp 3) (S6.mk 14 3 0 2 9 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_573 : contrib (h2Exp 3) (S6.mk 14 3 0 8 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_574 : contrib (h2Exp 3) (S6.mk 14 3 2 2 5 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_575 : contrib (h2Exp 3) (S6.mk 14 3 4 2 1 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_576 : contrib (h2Exp 3) (S6.mk 14 3 6 2 3 0) 0 = [(S6.mk 7 2 0 1 3 0, 7, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ)))), (S6.mk 10 1 0 0 2 0, 10, ((((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_577 : contrib (h2Exp 3) (S6.mk 14 4 1 0 2 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_578 : contrib (h2Exp 3) (S6.mk 14 4 1 0 8 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_579 : contrib (h2Exp 3) (S6.mk 14 4 1 6 2 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_580 : contrib (h2Exp 3) (S6.mk 14 4 3 0 4 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_581 : contrib (h2Exp 3) (S6.mk 14 4 5 0 0 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_582 : contrib (h2Exp 3) (S6.mk 14 4 7 0 2 1) 0 = [(S6.mk 10 1 0 0 2 0, 10, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_583 : contrib (h2Exp 3) (S6.mk 14 5 0 4 5 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_584 : contrib (h2Exp 3) (S6.mk 14 5 2 4 1 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_585 : contrib (h2Exp 3) (S6.mk 14 6 1 2 4 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_586 : contrib (h2Exp 3) (S6.mk 14 6 3 2 0 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_587 : contrib (h2Exp 3) (S6.mk 14 7 0 0 1 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_588 : contrib (h2Exp 3) (S6.mk 14 7 0 0 7 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_589 : contrib (h2Exp 3) (S6.mk 14 7 0 6 1 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_590 : contrib (h2Exp 3) (S6.mk 14 7 2 0 3 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_591 : contrib (h2Exp 3) (S6.mk 14 7 6 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_592 : contrib (h2Exp 3) (S6.mk 14 8 1 4 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_593 : contrib (h2Exp 3) (S6.mk 14 9 0 2 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_594 : contrib (h2Exp 3) (S6.mk 14 10 1 0 2 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_595 : contrib (h2Exp 3) (S6.mk 14 13 0 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_596 : contrib (h2Exp 3) (S6.mk 15 0 0 3 0 10) 0 = [] := by rfl
lemma contrib_h2Exp3_0_597 : contrib (h2Exp 3) (S6.mk 15 0 0 3 6 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_598 : contrib (h2Exp 3) (S6.mk 15 0 2 3 2 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_599 : contrib (h2Exp 3) (S6.mk 15 0 2 3 8 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_600 : contrib (h2Exp 3) (S6.mk 15 0 2 9 2 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_601 : contrib (h2Exp 3) (S6.mk 15 0 4 3 4 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_602 : contrib (h2Exp 3) (S6.mk 15 0 6 3 0 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_603 : contrib (h2Exp 3) (S6.mk 15 0 8 3 2 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_604 : contrib (h2Exp 3) (S6.mk 15 1 1 1 5 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_605 : contrib (h2Exp 3) (S6.mk 15 1 3 1 1 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_606 : contrib (h2Exp 3) (S6.mk 15 1 3 1 7 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_607 : contrib (h2Exp 3) (S6.mk 15 1 3 7 1 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_608 : contrib (h2Exp 3) (S6.mk 15 1 5 1 3 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_609 : contrib (h2Exp 3) (S6.mk 15 1 9 1 1 1) 0 = [(S6.mk 8 0 3 0 1 1, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_610 : contrib (h2Exp 3) (S6.mk 15 2 0 5 2 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_611 : contrib (h2Exp 3) (S6.mk 15 2 2 5 4 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_612 : contrib (h2Exp 3) (S6.mk 15 2 4 5 0 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_613 : contrib (h2Exp 3) (S6.mk 15 3 1 3 1 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_614 : contrib (h2Exp 3) (S6.mk 15 3 3 3 3 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_615 : contrib (h2Exp 3) (S6.mk 15 4 0 1 4 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_616 : contrib (h2Exp 3) (S6.mk 15 4 2 1 0 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_617 : contrib (h2Exp 3) (S6.mk 15 4 2 1 6 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_618 : contrib (h2Exp 3) (S6.mk 15 4 2 7 0 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_619 : contrib (h2Exp 3) (S6.mk 15 4 4 1 2 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_620 : contrib (h2Exp 3) (S6.mk 15 4 8 1 0 0) 0 = [(S6.mk 8 3 2 0 0 0, 8, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_621 : contrib (h2Exp 3) (S6.mk 15 6 0 3 0 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_622 : contrib (h2Exp 3) (S6.mk 15 6 2 3 2 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_623 : contrib (h2Exp 3) (S6.mk 15 7 3 1 1 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_624 : contrib (h2Exp 3) (S6.mk 15 10 2 1 0 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_625 : contrib (h2Exp 3) (S6.mk 16 0 1 4 4 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_626 : contrib (h2Exp 3) (S6.mk 16 0 3 4 0 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_627 : contrib (h2Exp 3) (S6.mk 16 0 5 4 2 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_628 : contrib (h2Exp 3) (S6.mk 16 1 0 2 1 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_629 : contrib (h2Exp 3) (S6.mk 16 1 0 2 7 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_630 : contrib (h2Exp 3) (S6.mk 16 1 0 8 1 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_631 : contrib (h2Exp 3) (S6.mk 16 1 2 2 3 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_632 : contrib (h2Exp 3) (S6.mk 16 1 4 2 5 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_633 : contrib (h2Exp 3) (S6.mk 16 1 6 2 1 2) 0 = [(S6.mk 9 0 0 1 1 2, 9, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_634 : contrib (h2Exp 3) (S6.mk 16 2 1 0 0 9) 0 = [] := by rfl
lemma contrib_h2Exp3_0_635 : contrib (h2Exp 3) (S6.mk 16 2 1 0 6 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_636 : contrib (h2Exp 3) (S6.mk 16 2 1 6 0 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_637 : contrib (h2Exp 3) (S6.mk 16 2 3 0 2 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_638 : contrib (h2Exp 3) (S6.mk 16 2 5 0 4 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_639 : contrib (h2Exp 3) (S6.mk 16 2 7 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_640 : contrib (h2Exp 3) (S6.mk 16 3 0 4 3 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_641 : contrib (h2Exp 3) (S6.mk 16 3 4 4 1 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_642 : contrib (h2Exp 3) (S6.mk 16 4 1 2 2 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_643 : contrib (h2Exp 3) (S6.mk 16 4 5 2 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_644 : contrib (h2Exp 3) (S6.mk 16 5 0 0 5 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_645 : contrib (h2Exp 3) (S6.mk 16 5 2 0 1 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_646 : contrib (h2Exp 3) (S6.mk 16 5 4 0 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_647 : contrib (h2Exp 3) (S6.mk 16 7 0 2 1 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_648 : contrib (h2Exp 3) (S6.mk 16 8 1 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_649 : contrib (h2Exp 3) (S6.mk 17 0 0 5 0 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_650 : contrib (h2Exp 3) (S6.mk 17 0 0 5 6 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_651 : contrib (h2Exp 3) (S6.mk 17 0 0 11 0 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_652 : contrib (h2Exp 3) (S6.mk 17 0 2 5 2 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_653 : contrib (h2Exp 3) (S6.mk 17 0 6 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_654 : contrib (h2Exp 3) (S6.mk 17 1 1 3 5 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_655 : contrib (h2Exp 3) (S6.mk 17 1 3 3 1 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_656 : contrib (h2Exp 3) (S6.mk 17 2 0 1 2 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_657 : contrib (h2Exp 3) (S6.mk 17 2 0 1 8 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_658 : contrib (h2Exp 3) (S6.mk 17 2 0 7 2 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_659 : contrib (h2Exp 3) (S6.mk 17 2 2 1 4 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_660 : contrib (h2Exp 3) (S6.mk 17 2 4 1 0 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_661 : contrib (h2Exp 3) (S6.mk 17 2 6 1 2 0) 0 = [(S6.mk 10 1 0 0 2 0, 10, ((((1 : ℂ) * (6 : ℕ)) * (1 : ℂ)) * ((1 / 2 : ℂ) * (1 : ℕ))))] := by rfl
lemma contrib_h2Exp3_0_662 : contrib (h2Exp 3) (S6.mk 17 3 1 5 1 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_663 : contrib (h2Exp 3) (S6.mk 17 4 0 3 4 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_664 : contrib (h2Exp 3) (S6.mk 17 4 2 3 0 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_665 : contrib (h2Exp 3) (S6.mk 17 5 1 1 3 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_666 : contrib (h2Exp 3) (S6.mk 17 6 0 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_667 : contrib (h2Exp 3) (S6.mk 17 8 0 1 2 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_668 : contrib (h2Exp 3) (S6.mk 18 0 1 0 4 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_669 : contrib (h2Exp 3) (S6.mk 18 0 3 0 0 7) 0 = [] := by rfl
lemma contrib_h2Exp3_0_670 : contrib (h2Exp 3) (S6.mk 18 0 3 0 6 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_671 : contrib (h2Exp 3) (S6.mk 18 0 3 6 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_672 : contrib (h2Exp 3) (S6.mk 18 0 5 0 2 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_673 : contrib (h2Exp 3) (S6.mk 18 0 9 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_674 : contrib (h2Exp 3) (S6.mk 18 1 0 4 1 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_675 : contrib (h2Exp 3) (S6.mk 18 1 2 4 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_676 : contrib (h2Exp 3) (S6.mk 18 2 1 2 0 5) 0 = [] := by rfl
lemma contrib_h2Exp3_0_677 : contrib (h2Exp 3) (S6.mk 18 2 3 2 2 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_678 : contrib (h2Exp 3) (S6.mk 18 3 0 0 3 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_679 : contrib (h2Exp 3) (S6.mk 18 3 2 0 5 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_680 : contrib (h2Exp 3) (S6.mk 18 3 4 0 1 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_681 : contrib (h2Exp 3) (S6.mk 18 5 2 2 1 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_682 : contrib (h2Exp 3) (S6.mk 18 6 3 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_683 : contrib (h2Exp 3) (S6.mk 19 0 0 1 0 8) 0 = [] := by rfl
lemma contrib_h2Exp3_0_684 : contrib (h2Exp 3) (S6.mk 19 0 0 1 6 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_685 : contrib (h2Exp 3) (S6.mk 19 0 0 7 0 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_686 : contrib (h2Exp 3) (S6.mk 19 0 2 1 2 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_687 : contrib (h2Exp 3) (S6.mk 19 0 4 1 4 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_688 : contrib (h2Exp 3) (S6.mk 19 0 6 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_689 : contrib (h2Exp 3) (S6.mk 19 2 0 3 2 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_690 : contrib (h2Exp 3) (S6.mk 19 2 4 3 0 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_691 : contrib (h2Exp 3) (S6.mk 19 3 1 1 1 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_692 : contrib (h2Exp 3) (S6.mk 19 6 0 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_693 : contrib (h2Exp 3) (S6.mk 20 0 1 2 4 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_694 : contrib (h2Exp 3) (S6.mk 20 0 3 2 0 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_695 : contrib (h2Exp 3) (S6.mk 20 1 0 0 1 6) 0 = [] := by rfl
lemma contrib_h2Exp3_0_696 : contrib (h2Exp 3) (S6.mk 20 1 0 0 7 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_697 : contrib (h2Exp 3) (S6.mk 20 1 0 6 1 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_698 : contrib (h2Exp 3) (S6.mk 20 1 2 0 3 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_699 : contrib (h2Exp 3) (S6.mk 20 1 6 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_700 : contrib (h2Exp 3) (S6.mk 20 2 1 4 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_701 : contrib (h2Exp 3) (S6.mk 20 3 0 2 3 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_702 : contrib (h2Exp 3) (S6.mk 20 4 1 0 2 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_703 : contrib (h2Exp 3) (S6.mk 20 7 0 0 1 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_704 : contrib (h2Exp 3) (S6.mk 21 0 0 3 0 4) 0 = [] := by rfl
lemma contrib_h2Exp3_0_705 : contrib (h2Exp 3) (S6.mk 21 0 2 3 2 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_706 : contrib (h2Exp 3) (S6.mk 21 1 3 1 1 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_707 : contrib (h2Exp 3) (S6.mk 21 4 2 1 0 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_708 : contrib (h2Exp 3) (S6.mk 22 1 0 2 1 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_709 : contrib (h2Exp 3) (S6.mk 22 2 1 0 0 3) 0 = [] := by rfl
lemma contrib_h2Exp3_0_710 : contrib (h2Exp 3) (S6.mk 23 0 0 5 0 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_711 : contrib (h2Exp 3) (S6.mk 23 2 0 1 2 0) 0 = [] := by rfl
lemma contrib_h2Exp3_0_712 : contrib (h2Exp 3) (S6.mk 24 0 3 0 0 1) 0 = [] := by rfl
lemma contrib_h2Exp3_0_713 : contrib (h2Exp 3) (S6.mk 25 0 0 1 0 2) 0 = [] := by rfl
lemma contrib_h2Exp3_0_714 : contrib (h2Exp 3) (S6.mk 26 1 0 0 1 0) 0 = [] := by rfl

lemma contrib0_cExp2_0 : contrib0 (cExp 2) (S6.mk 0 0 9 6 0 13) = [] := by rfl
lemma contrib0_cExp2_1 : contrib0 (cExp 2) (S6.mk 0 0 9 6 6 7) = [] := by rfl
lemma contrib0_cExp2_2 : contrib0 (cExp 2) (S6.mk 0 0 9 6 12 1) = [] := by rfl
lemma contrib0_cExp2_3 : contrib0 (cExp 2) (S6.mk 0 0 9 12 0 7) = [] := by rfl
lemma contrib0_cExp2_4 : contrib0 (cExp 2) (S6.mk 0 0 9 12 6 1) = [] := by rfl
lemma contrib0_cExp2_5 : contrib0 (cExp 2) (S6.mk 0 0 9 18 0 1) = [] := by rfl
lemma contrib0_cExp2_6 : contrib0 (cExp 2) (S6.mk 0 0 11 6 8 3) = [] := by rfl
lemma contrib0_cExp2_7 : contrib0 (cExp 2) (S6.mk 0 0 11 12 2 3) = [] := by rfl
lemma contrib0_cExp2_8 : contrib0 (cExp 2) (S6.mk 0 0 15 6 0 7) = [(S6.mk 0 0 3 5 0 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_9 : contrib0 (cExp 2) (S6.mk 0 0 15 6 6 1) = [] := by rfl
lemma contrib0_cExp2_10 : contrib0 (cExp 2) (S6.mk 0 0 17 6 2 3) = [(S6.mk 0 0 5 5 2 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_11 : contrib0 (cExp 2) (S6.mk 0 0 21 6 0 1) = [] := by rfl
lemma contrib0_cExp2_12 : contrib0 (cExp 2) (S6.mk 0 1 12 4 1 10) = [(S6.mk 0 1 0 3 1 8, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_13 : contrib0 (cExp 2) (S6.mk 0 1 14 4 3 6) = [(S6.mk 0 1 2 3 3 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_14 : contrib0 (cExp 2) (S6.mk 0 1 16 4 5 2) = [(S6.mk 0 1 4 3 5 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_15 : contrib0 (cExp 2) (S6.mk 0 1 18 4 1 4) = [(S6.mk 0 1 6 3 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_16 : contrib0 (cExp 2) (S6.mk 0 2 11 2 4 9) = [] := by rfl
lemma contrib0_cExp2_17 : contrib0 (cExp 2) (S6.mk 0 2 11 2 10 3) = [] := by rfl
lemma contrib0_cExp2_18 : contrib0 (cExp 2) (S6.mk 0 2 11 8 4 3) = [] := by rfl
lemma contrib0_cExp2_19 : contrib0 (cExp 2) (S6.mk 0 2 13 2 0 11) = [(S6.mk 0 2 1 1 0 9, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_20 : contrib0 (cExp 2) (S6.mk 0 2 15 2 2 7) = [(S6.mk 0 2 3 1 2 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_21 : contrib0 (cExp 2) (S6.mk 0 2 17 2 4 3) = [(S6.mk 0 2 5 1 4 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_22 : contrib0 (cExp 2) (S6.mk 0 2 19 2 0 5) = [(S6.mk 0 2 7 1 0 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_23 : contrib0 (cExp 2) (S6.mk 0 3 10 6 1 8) = [] := by rfl
lemma contrib0_cExp2_24 : contrib0 (cExp 2) (S6.mk 0 3 10 12 1 2) = [] := by rfl
lemma contrib0_cExp2_25 : contrib0 (cExp 2) (S6.mk 0 3 12 6 3 4) = [(S6.mk 0 3 0 5 3 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_26 : contrib0 (cExp 2) (S6.mk 0 3 16 6 1 2) = [(S6.mk 0 3 4 5 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_27 : contrib0 (cExp 2) (S6.mk 0 4 11 4 6 3) = [] := by rfl
lemma contrib0_cExp2_28 : contrib0 (cExp 2) (S6.mk 0 4 13 4 2 5) = [(S6.mk 0 4 1 3 2 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_29 : contrib0 (cExp 2) (S6.mk 0 4 17 4 0 3) = [(S6.mk 0 4 5 3 0 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_30 : contrib0 (cExp 2) (S6.mk 0 5 10 2 3 8) = [] := by rfl
lemma contrib0_cExp2_31 : contrib0 (cExp 2) (S6.mk 0 5 12 2 5 4) = [(S6.mk 0 5 0 1 5 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_32 : contrib0 (cExp 2) (S6.mk 0 5 14 2 1 6) = [(S6.mk 0 5 2 1 1 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_33 : contrib0 (cExp 2) (S6.mk 0 5 16 2 3 2) = [(S6.mk 0 5 4 1 3 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_34 : contrib0 (cExp 2) (S6.mk 0 6 9 6 0 7) = [] := by rfl
lemma contrib0_cExp2_35 : contrib0 (cExp 2) (S6.mk 0 6 9 6 6 1) = [] := by rfl
lemma contrib0_cExp2_36 : contrib0 (cExp 2) (S6.mk 0 6 9 12 0 1) = [] := by rfl
lemma contrib0_cExp2_37 : contrib0 (cExp 2) (S6.mk 0 6 11 6 2 3) = [] := by rfl
lemma contrib0_cExp2_38 : contrib0 (cExp 2) (S6.mk 0 7 10 4 5 2) = [] := by rfl
lemma contrib0_cExp2_39 : contrib0 (cExp 2) (S6.mk 0 7 12 4 1 4) = [(S6.mk 0 7 0 3 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_40 : contrib0 (cExp 2) (S6.mk 0 8 11 2 4 3) = [] := by rfl
lemma contrib0_cExp2_41 : contrib0 (cExp 2) (S6.mk 0 8 13 2 0 5) = [(S6.mk 0 8 1 1 0 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_42 : contrib0 (cExp 2) (S6.mk 0 12 9 6 0 1) = [] := by rfl
lemma contrib0_cExp2_43 : contrib0 (cExp 2) (S6.mk 1 0 12 7 0 8) = [(S6.mk 1 0 0 6 0 6, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_44 : contrib0 (cExp 2) (S6.mk 1 0 12 7 6 2) = [(S6.mk 1 0 0 6 6 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_45 : contrib0 (cExp 2) (S6.mk 1 0 14 7 2 4) = [(S6.mk 1 0 2 6 2 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_46 : contrib0 (cExp 2) (S6.mk 1 0 18 7 0 2) = [(S6.mk 1 0 6 6 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_47 : contrib0 (cExp 2) (S6.mk 1 1 13 5 5 3) = [(S6.mk 1 1 1 4 5 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_48 : contrib0 (cExp 2) (S6.mk 1 1 15 5 1 5) = [(S6.mk 1 1 3 4 1 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_49 : contrib0 (cExp 2) (S6.mk 1 2 12 3 2 8) = [(S6.mk 1 2 0 2 2 6, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_50 : contrib0 (cExp 2) (S6.mk 1 2 12 9 2 2) = [(S6.mk 0 1 6 3 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 8 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_51 : contrib0 (cExp 2) (S6.mk 1 2 14 3 4 4) = [(S6.mk 1 2 2 2 4 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_52 : contrib0 (cExp 2) (S6.mk 1 2 18 3 2 2) = [(S6.mk 1 2 6 2 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_53 : contrib0 (cExp 2) (S6.mk 1 3 7 1 7 9) = [] := by rfl
lemma contrib0_cExp2_54 : contrib0 (cExp 2) (S6.mk 1 3 7 1 13 3) = [] := by rfl
lemma contrib0_cExp2_55 : contrib0 (cExp 2) (S6.mk 1 3 7 7 7 3) = [(S6.mk 0 2 1 1 6 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_56 : contrib0 (cExp 2) (S6.mk 1 3 9 1 3 11) = [] := by rfl
lemma contrib0_cExp2_57 : contrib0 (cExp 2) (S6.mk 1 3 9 1 9 5) = [] := by rfl
lemma contrib0_cExp2_58 : contrib0 (cExp 2) (S6.mk 1 3 9 7 3 5) = [(S6.mk 0 2 3 1 2 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_59 : contrib0 (cExp 2) (S6.mk 1 3 11 1 5 7) = [] := by rfl
lemma contrib0_cExp2_60 : contrib0 (cExp 2) (S6.mk 1 3 11 1 11 1) = [] := by rfl
lemma contrib0_cExp2_61 : contrib0 (cExp 2) (S6.mk 1 3 11 7 5 1) = [(S6.mk 0 2 5 1 4 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_62 : contrib0 (cExp 2) (S6.mk 1 3 13 1 1 9) = [(S6.mk 1 3 1 0 1 7, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_63 : contrib0 (cExp 2) (S6.mk 1 3 13 1 7 3) = [(S6.mk 1 3 1 0 7 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_64 : contrib0 (cExp 2) (S6.mk 1 3 13 7 1 3) = [(S6.mk 0 2 7 1 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 1 6 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_65 : contrib0 (cExp 2) (S6.mk 1 3 15 1 3 5) = [(S6.mk 1 3 3 0 3 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_66 : contrib0 (cExp 2) (S6.mk 1 3 17 1 5 1) = [] := by rfl
lemma contrib0_cExp2_67 : contrib0 (cExp 2) (S6.mk 1 4 8 5 6 4) = [] := by rfl
lemma contrib0_cExp2_68 : contrib0 (cExp 2) (S6.mk 1 4 10 5 2 6) = [] := by rfl
lemma contrib0_cExp2_69 : contrib0 (cExp 2) (S6.mk 1 4 12 5 4 2) = [(S6.mk 1 4 0 4 4 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_70 : contrib0 (cExp 2) (S6.mk 1 5 7 3 3 9) = [] := by rfl
lemma contrib0_cExp2_71 : contrib0 (cExp 2) (S6.mk 1 5 7 3 9 3) = [] := by rfl
lemma contrib0_cExp2_72 : contrib0 (cExp 2) (S6.mk 1 5 7 9 3 3) = [(S6.mk 0 4 1 3 2 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_73 : contrib0 (cExp 2) (S6.mk 1 5 9 3 5 5) = [] := by rfl
lemma contrib0_cExp2_74 : contrib0 (cExp 2) (S6.mk 1 5 11 3 1 7) = [] := by rfl
lemma contrib0_cExp2_75 : contrib0 (cExp 2) (S6.mk 1 5 11 3 7 1) = [] := by rfl
lemma contrib0_cExp2_76 : contrib0 (cExp 2) (S6.mk 1 5 11 9 1 1) = [(S6.mk 0 4 5 3 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_77 : contrib0 (cExp 2) (S6.mk 1 5 13 3 3 3) = [(S6.mk 1 5 1 2 3 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_78 : contrib0 (cExp 2) (S6.mk 1 5 17 3 1 1) = [] := by rfl
lemma contrib0_cExp2_79 : contrib0 (cExp 2) (S6.mk 1 6 6 1 6 8) = [] := by rfl
lemma contrib0_cExp2_80 : contrib0 (cExp 2) (S6.mk 1 6 6 1 12 2) = [] := by rfl
lemma contrib0_cExp2_81 : contrib0 (cExp 2) (S6.mk 1 6 6 7 6 2) = [(S6.mk 0 5 0 1 5 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_82 : contrib0 (cExp 2) (S6.mk 1 6 8 1 2 10) = [] := by rfl
lemma contrib0_cExp2_83 : contrib0 (cExp 2) (S6.mk 1 6 8 1 8 4) = [] := by rfl
lemma contrib0_cExp2_84 : contrib0 (cExp 2) (S6.mk 1 6 8 7 2 4) = [(S6.mk 0 5 2 1 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_85 : contrib0 (cExp 2) (S6.mk 1 6 10 1 4 6) = [] := by rfl
lemma contrib0_cExp2_86 : contrib0 (cExp 2) (S6.mk 1 6 10 1 10 0) = [] := by rfl
lemma contrib0_cExp2_87 : contrib0 (cExp 2) (S6.mk 1 6 10 7 4 0) = [(S6.mk 0 5 4 1 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_88 : contrib0 (cExp 2) (S6.mk 1 6 12 1 6 2) = [(S6.mk 1 6 0 0 6 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_89 : contrib0 (cExp 2) (S6.mk 1 6 14 1 2 4) = [(S6.mk 1 6 2 0 2 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_90 : contrib0 (cExp 2) (S6.mk 1 7 7 5 5 3) = [] := by rfl
lemma contrib0_cExp2_91 : contrib0 (cExp 2) (S6.mk 1 7 9 5 1 5) = [] := by rfl
lemma contrib0_cExp2_92 : contrib0 (cExp 2) (S6.mk 1 7 11 5 3 1) = [] := by rfl
lemma contrib0_cExp2_93 : contrib0 (cExp 2) (S6.mk 1 8 6 3 2 8) = [] := by rfl
lemma contrib0_cExp2_94 : contrib0 (cExp 2) (S6.mk 1 8 6 3 8 2) = [] := by rfl
lemma contrib0_cExp2_95 : contrib0 (cExp 2) (S6.mk 1 8 6 9 2 2) = [(S6.mk 0 7 0 3 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_96 : contrib0 (cExp 2) (S6.mk 1 8 8 3 4 4) = [] := by rfl
lemma contrib0_cExp2_97 : contrib0 (cExp 2) (S6.mk 1 8 10 3 6 0) = [] := by rfl
lemma contrib0_cExp2_98 : contrib0 (cExp 2) (S6.mk 1 8 12 3 2 2) = [(S6.mk 1 8 0 2 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_99 : contrib0 (cExp 2) (S6.mk 1 9 7 1 1 9) = [] := by rfl
lemma contrib0_cExp2_100 : contrib0 (cExp 2) (S6.mk 1 9 9 1 3 5) = [] := by rfl
lemma contrib0_cExp2_101 : contrib0 (cExp 2) (S6.mk 1 9 11 1 5 1) = [] := by rfl
lemma contrib0_cExp2_102 : contrib0 (cExp 2) (S6.mk 1 9 13 1 1 3) = [(S6.mk 1 9 1 0 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_103 : contrib0 (cExp 2) (S6.mk 1 10 6 5 4 2) = [] := by rfl
lemma contrib0_cExp2_104 : contrib0 (cExp 2) (S6.mk 1 10 10 5 2 0) = [] := by rfl
lemma contrib0_cExp2_105 : contrib0 (cExp 2) (S6.mk 1 11 7 3 3 3) = [] := by rfl
lemma contrib0_cExp2_106 : contrib0 (cExp 2) (S6.mk 1 11 11 3 1 1) = [] := by rfl
lemma contrib0_cExp2_107 : contrib0 (cExp 2) (S6.mk 1 12 8 1 2 4) = [] := by rfl
lemma contrib0_cExp2_108 : contrib0 (cExp 2) (S6.mk 1 14 6 3 2 2) = [] := by rfl
lemma contrib0_cExp2_109 : contrib0 (cExp 2) (S6.mk 2 0 9 2 6 9) = [] := by rfl
lemma contrib0_cExp2_110 : contrib0 (cExp 2) (S6.mk 2 0 9 8 6 3) = [] := by rfl
lemma contrib0_cExp2_111 : contrib0 (cExp 2) (S6.mk 2 0 11 2 2 11) = [] := by rfl
lemma contrib0_cExp2_112 : contrib0 (cExp 2) (S6.mk 2 0 11 8 2 5) = [] := by rfl
lemma contrib0_cExp2_113 : contrib0 (cExp 2) (S6.mk 2 0 13 2 4 7) = [(S6.mk 2 0 1 1 4 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_114 : contrib0 (cExp 2) (S6.mk 2 0 13 2 10 1) = [] := by rfl
lemma contrib0_cExp2_115 : contrib0 (cExp 2) (S6.mk 2 0 15 2 6 3) = [(S6.mk 2 0 3 1 6 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_116 : contrib0 (cExp 2) (S6.mk 2 0 17 2 2 5) = [(S6.mk 2 0 5 1 2 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_117 : contrib0 (cExp 2) (S6.mk 2 1 12 6 1 6) = [(S6.mk 0 0 3 5 0 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 6 0 0 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 3 5 0 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 0 3 5 0 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 1 0 5 1 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_118 : contrib0 (cExp 2) (S6.mk 2 1 14 6 3 2) = [(S6.mk 0 0 5 5 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 8 0 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 5 5 2 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 0 5 5 2 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 1 2 5 3 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_119 : contrib0 (cExp 2) (S6.mk 2 2 9 4 2 9) = [(S6.mk 0 1 0 3 1 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 3 1 8, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 1 0 3 1 8, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_120 : contrib0 (cExp 2) (S6.mk 2 2 9 4 8 3) = [(S6.mk 0 1 0 3 7 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 3 7 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 1 0 3 7 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_121 : contrib0 (cExp 2) (S6.mk 2 2 9 10 2 3) = [(S6.mk 0 1 0 9 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 3 4 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 9 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 1 0 9 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_122 : contrib0 (cExp 2) (S6.mk 2 2 11 4 4 5) = [(S6.mk 0 1 2 3 3 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 2 3 3 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 1 2 3 3 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_123 : contrib0 (cExp 2) (S6.mk 2 2 13 4 6 1) = [(S6.mk 0 1 4 3 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 4 3 5 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 1 4 3 5 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_124 : contrib0 (cExp 2) (S6.mk 2 2 15 4 2 3) = [(S6.mk 0 1 6 3 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 6 3 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 1 6 3 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 2 3 3 2 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_125 : contrib0 (cExp 2) (S6.mk 2 3 8 2 5 8) = [] := by rfl
lemma contrib0_cExp2_126 : contrib0 (cExp 2) (S6.mk 2 3 8 2 11 2) = [] := by rfl
lemma contrib0_cExp2_127 : contrib0 (cExp 2) (S6.mk 2 3 8 8 5 2) = [(S6.mk 1 2 2 2 4 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_128 : contrib0 (cExp 2) (S6.mk 2 3 10 2 1 10) = [(S6.mk 0 2 1 1 0 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 1 1 0 9, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 2 1 1 0 9, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_129 : contrib0 (cExp 2) (S6.mk 2 3 10 2 7 4) = [(S6.mk 0 2 1 1 6 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 1 1 6 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 2 1 1 6 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_130 : contrib0 (cExp 2) (S6.mk 2 3 12 2 3 6) = [(S6.mk 0 2 3 1 2 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 3 1 2 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 2 3 1 2 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 0 1 3 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_131 : contrib0 (cExp 2) (S6.mk 2 3 14 2 5 2) = [(S6.mk 0 2 5 1 4 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 5 1 4 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 2 5 1 4 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 2 1 5 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_132 : contrib0 (cExp 2) (S6.mk 2 3 16 2 1 4) = [(S6.mk 0 2 7 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 7 1 0 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 2 7 1 0 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 4 1 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_133 : contrib0 (cExp 2) (S6.mk 2 4 7 6 2 7) = [(S6.mk 1 3 1 0 1 7, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_134 : contrib0 (cExp 2) (S6.mk 2 4 7 6 8 1) = [(S6.mk 1 3 1 0 7 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_135 : contrib0 (cExp 2) (S6.mk 2 4 9 6 4 3) = [(S6.mk 0 3 0 5 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 3 0 3 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 0 5 3 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 3 0 5 3 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_136 : contrib0 (cExp 2) (S6.mk 2 4 13 6 2 1) = [(S6.mk 0 3 4 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 7 0 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 4 5 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 3 4 5 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_137 : contrib0 (cExp 2) (S6.mk 2 5 8 4 7 2) = [] := by rfl
lemma contrib0_cExp2_138 : contrib0 (cExp 2) (S6.mk 2 5 14 4 1 2) = [(S6.mk 0 4 5 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 5 3 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 4 5 3 0 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 5 2 3 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_139 : contrib0 (cExp 2) (S6.mk 2 6 7 2 10 1) = [] := by rfl
lemma contrib0_cExp2_140 : contrib0 (cExp 2) (S6.mk 2 6 7 8 4 1) = [(S6.mk 1 5 1 2 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_141 : contrib0 (cExp 2) (S6.mk 2 6 9 2 6 3) = [(S6.mk 0 5 0 1 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 0 1 5 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 5 0 1 5 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_142 : contrib0 (cExp 2) (S6.mk 2 6 11 2 2 5) = [(S6.mk 0 5 2 1 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 2 1 1 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 5 2 1 1 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_143 : contrib0 (cExp 2) (S6.mk 2 6 13 2 4 1) = [(S6.mk 0 5 4 1 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 4 1 3 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 0 5 4 1 3 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_144 : contrib0 (cExp 2) (S6.mk 2 7 6 6 1 6) = [(S6.mk 1 6 0 0 0 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_145 : contrib0 (cExp 2) (S6.mk 2 7 6 6 7 0) = [(S6.mk 1 6 0 0 6 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_146 : contrib0 (cExp 2) (S6.mk 2 7 6 12 1 0) = [(S6.mk 1 6 0 6 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_147 : contrib0 (cExp 2) (S6.mk 2 7 8 6 3 2) = [(S6.mk 1 6 2 0 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_148 : contrib0 (cExp 2) (S6.mk 2 9 6 2 3 6) = [] := by rfl
lemma contrib0_cExp2_149 : contrib0 (cExp 2) (S6.mk 2 9 6 2 9 0) = [] := by rfl
lemma contrib0_cExp2_150 : contrib0 (cExp 2) (S6.mk 2 9 6 8 3 0) = [(S6.mk 1 8 0 2 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_151 : contrib0 (cExp 2) (S6.mk 2 9 8 2 5 2) = [] := by rfl
lemma contrib0_cExp2_152 : contrib0 (cExp 2) (S6.mk 2 9 12 2 3 0) = [] := by rfl
lemma contrib0_cExp2_153 : contrib0 (cExp 2) (S6.mk 2 10 7 6 2 1) = [(S6.mk 1 9 1 0 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_154 : contrib0 (cExp 2) (S6.mk 2 11 6 4 5 0) = [] := by rfl
lemma contrib0_cExp2_155 : contrib0 (cExp 2) (S6.mk 2 11 8 4 1 2) = [] := by rfl
lemma contrib0_cExp2_156 : contrib0 (cExp 2) (S6.mk 2 12 7 2 4 1) = [] := by rfl
lemma contrib0_cExp2_157 : contrib0 (cExp 2) (S6.mk 2 15 6 2 3 0) = [] := by rfl
lemma contrib0_cExp2_158 : contrib0 (cExp 2) (S6.mk 3 0 12 3 6 4) = [(S6.mk 3 0 0 2 6 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_159 : contrib0 (cExp 2) (S6.mk 3 1 9 1 1 13) = [(S6.mk 1 0 0 0 0 12, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 0 0 12, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 0 0 0 0 12, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_160 : contrib0 (cExp 2) (S6.mk 3 1 9 1 7 7) = [(S6.mk 1 0 0 0 6 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 0 6 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 0 0 0 6 6, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_161 : contrib0 (cExp 2) (S6.mk 3 1 9 1 13 1) = [(S6.mk 1 0 0 0 12 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 0 12 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 0 0 0 12 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_162 : contrib0 (cExp 2) (S6.mk 3 1 9 7 1 7) = [(S6.mk 1 0 0 6 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 3 1 0 7, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 6 0 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 0 0 6 0 6, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_163 : contrib0 (cExp 2) (S6.mk 3 1 9 7 7 1) = [(S6.mk 1 0 0 6 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 3 1 6 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 6 6 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 0 0 6 6 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_164 : contrib0 (cExp 2) (S6.mk 3 1 9 13 1 1) = [(S6.mk 1 0 0 12 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 3 7 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 12 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 0 0 12 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_165 : contrib0 (cExp 2) (S6.mk 3 1 15 1 7 1) = [(S6.mk 1 0 6 0 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 6 0 6 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 0 6 0 6 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_166 : contrib0 (cExp 2) (S6.mk 3 3 11 3 5 3) = [(S6.mk 1 2 2 2 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 2 2 4 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 2 2 2 4 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_167 : contrib0 (cExp 2) (S6.mk 3 3 15 3 3 1) = [(S6.mk 1 2 6 2 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 6 2 2 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 2 6 2 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_168 : contrib0 (cExp 2) (S6.mk 4 0 9 4 6 5) = [] := by rfl
lemma contrib0_cExp2_169 : contrib0 (cExp 2) (S6.mk 4 0 11 4 2 7) = [] := by rfl
lemma contrib0_cExp2_170 : contrib0 (cExp 2) (S6.mk 4 0 11 4 8 1) = [] := by rfl
lemma contrib0_cExp2_171 : contrib0 (cExp 2) (S6.mk 4 0 11 10 2 1) = [(S6.mk 0 0 5 5 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_172 : contrib0 (cExp 2) (S6.mk 4 0 17 4 2 1) = [] := by rfl
lemma contrib0_cExp2_173 : contrib0 (cExp 2) (S6.mk 4 1 6 2 7 8) = [] := by rfl
lemma contrib0_cExp2_174 : contrib0 (cExp 2) (S6.mk 4 1 6 2 13 2) = [] := by rfl
lemma contrib0_cExp2_175 : contrib0 (cExp 2) (S6.mk 4 1 6 8 7 2) = [(S6.mk 0 1 0 3 7 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 2 6 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_176 : contrib0 (cExp 2) (S6.mk 4 1 8 2 3 10) = [] := by rfl
lemma contrib0_cExp2_177 : contrib0 (cExp 2) (S6.mk 4 1 8 2 9 4) = [] := by rfl
lemma contrib0_cExp2_178 : contrib0 (cExp 2) (S6.mk 4 1 8 8 3 4) = [(S6.mk 0 1 2 3 3 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 2 2 2 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_179 : contrib0 (cExp 2) (S6.mk 4 1 10 2 5 6) = [(S6.mk 2 0 1 1 4 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 1 1 4 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 0 1 1 4 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_180 : contrib0 (cExp 2) (S6.mk 4 1 10 2 11 0) = [] := by rfl
lemma contrib0_cExp2_181 : contrib0 (cExp 2) (S6.mk 4 1 10 8 5 0) = [(S6.mk 0 1 4 3 5 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 4 2 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_182 : contrib0 (cExp 2) (S6.mk 4 1 12 2 7 2) = [(S6.mk 2 0 3 1 6 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 3 1 6 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 0 3 1 6 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 1 7 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_183 : contrib0 (cExp 2) (S6.mk 4 1 14 2 3 4) = [(S6.mk 2 0 5 1 2 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 5 1 2 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 0 5 1 2 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 2 1 3 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_184 : contrib0 (cExp 2) (S6.mk 4 1 16 2 5 0) = [] := by rfl
lemma contrib0_cExp2_185 : contrib0 (cExp 2) (S6.mk 4 1 18 2 1 2) = [(S6.mk 2 0 9 1 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 0 9 1 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 0 9 1 0 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 6 1 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_186 : contrib0 (cExp 2) (S6.mk 4 2 7 0 6 9) = [] := by rfl
lemma contrib0_cExp2_187 : contrib0 (cExp 2) (S6.mk 4 2 7 0 12 3) = [] := by rfl
lemma contrib0_cExp2_188 : contrib0 (cExp 2) (S6.mk 4 2 7 6 6 3) = [(S6.mk 0 0 1 5 4 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 1 1 6 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 1 0 5 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 1 5 4 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_189 : contrib0 (cExp 2) (S6.mk 4 2 9 0 2 11) = [] := by rfl
lemma contrib0_cExp2_190 : contrib0 (cExp 2) (S6.mk 4 2 9 0 8 5) = [] := by rfl
lemma contrib0_cExp2_191 : contrib0 (cExp 2) (S6.mk 4 2 9 6 2 5) = [(S6.mk 0 0 3 5 0 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 1 0 5 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 3 1 2 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 3 0 1 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 3 5 0 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 1 0 5 1 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 1 0 5 1 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_192 : contrib0 (cExp 2) (S6.mk 4 2 11 0 4 7) = [] := by rfl
lemma contrib0_cExp2_193 : contrib0 (cExp 2) (S6.mk 4 2 11 0 10 1) = [] := by rfl
lemma contrib0_cExp2_194 : contrib0 (cExp 2) (S6.mk 4 2 11 6 4 1) = [(S6.mk 0 0 5 5 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 1 2 5 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 5 1 4 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 5 0 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 0 5 5 2 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 1 2 5 3 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 1 2 5 3 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_195 : contrib0 (cExp 2) (S6.mk 4 2 13 0 6 3) = [] := by rfl
lemma contrib0_cExp2_196 : contrib0 (cExp 2) (S6.mk 4 2 15 0 2 5) = [] := by rfl
lemma contrib0_cExp2_197 : contrib0 (cExp 2) (S6.mk 4 2 17 0 4 1) = [] := by rfl
lemma contrib0_cExp2_198 : contrib0 (cExp 2) (S6.mk 4 3 6 4 3 8) = [(S6.mk 0 1 0 3 1 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 3 1 8, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_199 : contrib0 (cExp 2) (S6.mk 4 3 6 4 9 2) = [(S6.mk 0 1 0 3 7 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 3 7 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_200 : contrib0 (cExp 2) (S6.mk 4 3 6 10 3 2) = [(S6.mk 0 1 0 9 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 0 5 3 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 0 4 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 9 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_201 : contrib0 (cExp 2) (S6.mk 4 3 8 4 5 4) = [(S6.mk 0 1 2 3 3 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 2 3 3 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_202 : contrib0 (cExp 2) (S6.mk 4 3 10 4 7 0) = [(S6.mk 0 1 4 3 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 4 3 5 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_203 : contrib0 (cExp 2) (S6.mk 4 3 12 4 3 2) = [(S6.mk 0 1 6 3 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 2 3 3 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 6 3 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 2 3 3 2 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 2 3 3 2 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 3 0 3 3 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_204 : contrib0 (cExp 2) (S6.mk 4 4 7 2 2 9) = [(S6.mk 0 2 1 1 0 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 1 1 0 9, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_205 : contrib0 (cExp 2) (S6.mk 4 4 7 2 8 3) = [(S6.mk 0 2 1 1 6 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 1 1 6 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_206 : contrib0 (cExp 2) (S6.mk 4 4 7 8 2 3) = [(S6.mk 0 2 1 7 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 1 3 2 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 1 2 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 1 7 0 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_207 : contrib0 (cExp 2) (S6.mk 4 4 9 2 4 5) = [(S6.mk 0 2 3 1 2 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 3 0 1 3 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 3 1 2 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 0 1 3 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 0 1 3 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_208 : contrib0 (cExp 2) (S6.mk 4 4 11 2 6 1) = [(S6.mk 0 2 5 1 4 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 3 2 1 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 5 1 4 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 2 1 5 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 2 1 5 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_209 : contrib0 (cExp 2) (S6.mk 4 4 13 2 2 3) = [(S6.mk 0 2 7 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 3 4 1 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 7 1 0 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 4 1 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 4 1 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 4 1 1 2 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_210 : contrib0 (cExp 2) (S6.mk 4 5 6 0 5 8) = [] := by rfl
lemma contrib0_cExp2_211 : contrib0 (cExp 2) (S6.mk 4 5 6 0 11 2) = [] := by rfl
lemma contrib0_cExp2_212 : contrib0 (cExp 2) (S6.mk 4 5 6 6 5 2) = [(S6.mk 0 3 0 5 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 0 1 5 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 4 0 0 4 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 0 5 3 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_213 : contrib0 (cExp 2) (S6.mk 4 5 8 0 1 10) = [] := by rfl
lemma contrib0_cExp2_214 : contrib0 (cExp 2) (S6.mk 4 5 8 0 7 4) = [] := by rfl
lemma contrib0_cExp2_215 : contrib0 (cExp 2) (S6.mk 4 5 8 6 1 4) = [(S6.mk 0 5 2 1 1 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 4 2 0 0 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_216 : contrib0 (cExp 2) (S6.mk 4 5 10 0 3 6) = [] := by rfl
lemma contrib0_cExp2_217 : contrib0 (cExp 2) (S6.mk 4 5 10 0 9 0) = [] := by rfl
lemma contrib0_cExp2_218 : contrib0 (cExp 2) (S6.mk 4 5 10 6 3 0) = [(S6.mk 0 3 4 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 4 1 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 4 4 0 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 4 5 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_219 : contrib0 (cExp 2) (S6.mk 4 5 12 0 5 2) = [] := by rfl
lemma contrib0_cExp2_220 : contrib0 (cExp 2) (S6.mk 4 5 14 0 1 4) = [] := by rfl
lemma contrib0_cExp2_221 : contrib0 (cExp 2) (S6.mk 4 5 16 0 3 0) = [] := by rfl
lemma contrib0_cExp2_222 : contrib0 (cExp 2) (S6.mk 4 6 7 4 4 3) = [(S6.mk 0 4 1 3 2 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 1 3 2 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_223 : contrib0 (cExp 2) (S6.mk 4 6 9 4 0 5) = [] := by rfl
lemma contrib0_cExp2_224 : contrib0 (cExp 2) (S6.mk 4 6 11 4 2 1) = [(S6.mk 0 4 5 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 5 2 3 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 5 3 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 5 2 3 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 5 2 3 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_225 : contrib0 (cExp 2) (S6.mk 4 7 6 2 1 8) = [] := by rfl
lemma contrib0_cExp2_226 : contrib0 (cExp 2) (S6.mk 4 7 6 2 7 2) = [(S6.mk 0 5 0 1 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 0 1 5 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_227 : contrib0 (cExp 2) (S6.mk 4 7 6 8 1 2) = [(S6.mk 0 7 0 3 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 6 0 2 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_228 : contrib0 (cExp 2) (S6.mk 4 7 8 2 3 4) = [(S6.mk 0 5 2 1 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 2 1 1 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_229 : contrib0 (cExp 2) (S6.mk 4 7 10 2 5 0) = [(S6.mk 0 5 4 1 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 4 1 3 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_230 : contrib0 (cExp 2) (S6.mk 4 7 12 2 1 2) = [(S6.mk 2 6 3 1 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 6 3 1 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 6 3 1 0 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 7 0 1 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_231 : contrib0 (cExp 2) (S6.mk 4 8 7 0 6 3) = [] := by rfl
lemma contrib0_cExp2_232 : contrib0 (cExp 2) (S6.mk 4 8 7 6 0 3) = [(S6.mk 0 8 1 1 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_233 : contrib0 (cExp 2) (S6.mk 4 8 9 0 2 5) = [] := by rfl
lemma contrib0_cExp2_234 : contrib0 (cExp 2) (S6.mk 4 8 11 0 4 1) = [] := by rfl
lemma contrib0_cExp2_235 : contrib0 (cExp 2) (S6.mk 4 8 13 0 0 3) = [] := by rfl
lemma contrib0_cExp2_236 : contrib0 (cExp 2) (S6.mk 4 9 6 4 3 2) = [(S6.mk 0 7 0 3 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 7 0 3 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_237 : contrib0 (cExp 2) (S6.mk 4 9 10 4 1 0) = [] := by rfl
lemma contrib0_cExp2_238 : contrib0 (cExp 2) (S6.mk 4 10 7 2 2 3) = [(S6.mk 0 8 1 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 8 1 1 0 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_239 : contrib0 (cExp 2) (S6.mk 4 10 11 2 0 1) = [] := by rfl
lemma contrib0_cExp2_240 : contrib0 (cExp 2) (S6.mk 4 11 6 0 5 2) = [] := by rfl
lemma contrib0_cExp2_241 : contrib0 (cExp 2) (S6.mk 4 11 8 0 1 4) = [] := by rfl
lemma contrib0_cExp2_242 : contrib0 (cExp 2) (S6.mk 4 11 10 0 3 0) = [] := by rfl
lemma contrib0_cExp2_243 : contrib0 (cExp 2) (S6.mk 4 13 6 2 1 2) = [] := by rfl
lemma contrib0_cExp2_244 : contrib0 (cExp 2) (S6.mk 4 14 7 0 0 3) = [] := by rfl
lemma contrib0_cExp2_245 : contrib0 (cExp 2) (S6.mk 5 0 10 5 4 4) = [(S6.mk 0 0 1 5 4 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 4 0 4 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 1 5 4 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_246 : contrib0 (cExp 2) (S6.mk 5 0 12 5 0 6) = [(S6.mk 0 0 3 5 0 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 6 0 0 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 3 5 0 5, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 0 0 4 0 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_247 : contrib0 (cExp 2) (S6.mk 5 0 14 5 2 2) = [(S6.mk 0 0 5 5 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 8 0 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 5 5 2 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 0 2 4 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_248 : contrib0 (cExp 2) (S6.mk 5 1 7 3 5 7) = [] := by rfl
lemma contrib0_cExp2_249 : contrib0 (cExp 2) (S6.mk 5 1 7 3 11 1) = [] := by rfl
lemma contrib0_cExp2_250 : contrib0 (cExp 2) (S6.mk 5 1 7 9 5 1) = [(S6.mk 1 1 1 4 5 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 1 3 4 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_251 : contrib0 (cExp 2) (S6.mk 5 1 9 3 1 9) = [(S6.mk 0 1 0 3 1 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 2 0 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 3 1 8, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 0 2 0 8, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 0 2 0 8, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_252 : contrib0 (cExp 2) (S6.mk 5 1 9 3 7 3) = [(S6.mk 0 1 0 3 7 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 2 6 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 3 7 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 0 2 6 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 0 2 6 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_253 : contrib0 (cExp 2) (S6.mk 5 1 9 9 1 3) = [(S6.mk 0 1 0 9 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 8 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 3 4 1 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 3 3 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 9 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 0 8 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 0 8 0 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_254 : contrib0 (cExp 2) (S6.mk 5 1 11 3 3 5) = [(S6.mk 0 1 2 3 3 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 2 2 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 2 3 3 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 2 2 2 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 2 2 2 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_255 : contrib0 (cExp 2) (S6.mk 5 1 13 3 5 1) = [(S6.mk 0 1 4 3 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 4 2 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 4 3 5 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 4 2 4 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 4 2 4 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_256 : contrib0 (cExp 2) (S6.mk 5 1 15 3 1 3) = [(S6.mk 0 1 6 3 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 6 2 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 6 3 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 6 2 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 6 2 0 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 1 3 2 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_257 : contrib0 (cExp 2) (S6.mk 5 2 6 7 2 6) = [(S6.mk 1 0 0 6 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 2 2 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 1 1 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 6 0 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_258 : contrib0 (cExp 2) (S6.mk 5 2 6 13 2 0) = [(S6.mk 1 0 0 12 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 8 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 7 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 12 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_259 : contrib0 (cExp 2) (S6.mk 5 2 8 1 4 8) = [(S6.mk 1 0 2 0 2 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 2 0 2 8, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_260 : contrib0 (cExp 2) (S6.mk 5 2 8 1 10 2) = [(S6.mk 1 0 2 0 8 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 2 0 8 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_261 : contrib0 (cExp 2) (S6.mk 5 2 8 7 4 2) = [(S6.mk 1 0 2 6 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 2 2 4 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 2 1 3 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 2 6 2 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_262 : contrib0 (cExp 2) (S6.mk 5 2 10 1 0 10) = [(S6.mk 0 2 1 1 0 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 2 1 1 0 9, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_263 : contrib0 (cExp 2) (S6.mk 5 2 10 1 6 4) = [(S6.mk 1 0 4 0 4 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 1 1 6 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 1 0 5 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 1 1 6 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 0 4 0 4 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 1 0 5 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 1 0 5 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_264 : contrib0 (cExp 2) (S6.mk 5 2 10 7 0 4) = [(S6.mk 0 2 1 7 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 2 4 2 0 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 2 1 7 0 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_265 : contrib0 (cExp 2) (S6.mk 5 2 12 1 2 6) = [(S6.mk 1 0 6 0 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 3 1 2 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 3 0 1 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 3 1 2 5, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 0 6 0 0 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 3 0 1 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 3 0 1 5, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 2 0 0 2 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_266 : contrib0 (cExp 2) (S6.mk 5 2 12 7 2 0) = [(S6.mk 1 0 6 6 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 6 2 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 6 1 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 6 6 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_267 : contrib0 (cExp 2) (S6.mk 5 2 14 1 4 2) = [(S6.mk 1 0 8 0 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 5 1 4 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 5 0 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 5 1 4 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 0 8 0 2 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 5 0 3 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 5 0 3 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 2 2 0 4 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_268 : contrib0 (cExp 2) (S6.mk 5 2 16 1 0 4) = [(S6.mk 0 2 7 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 2 7 1 0 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 2 4 0 0 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_269 : contrib0 (cExp 2) (S6.mk 5 3 7 5 1 7) = [(S6.mk 1 3 1 0 1 7, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_270 : contrib0 (cExp 2) (S6.mk 5 3 7 5 7 1) = [(S6.mk 1 1 1 4 5 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 1 0 7 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 1 1 4 5 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_271 : contrib0 (cExp 2) (S6.mk 5 3 7 11 1 1) = [(S6.mk 1 3 1 6 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 1 5 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_272 : contrib0 (cExp 2) (S6.mk 5 3 9 5 3 3) = [(S6.mk 1 1 3 4 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 3 0 5 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 0 4 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 3 0 3 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 3 0 5 3 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 1 3 4 1 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 2 0 4 2 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 2 0 4 2 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_273 : contrib0 (cExp 2) (S6.mk 5 3 13 5 1 1) = [(S6.mk 0 3 4 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 4 4 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 7 0 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 3 4 5 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 2 4 4 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 2 4 4 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_274 : contrib0 (cExp 2) (S6.mk 5 4 6 3 4 6) = [(S6.mk 1 2 0 2 2 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 2 2 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_275 : contrib0 (cExp 2) (S6.mk 5 4 6 3 10 0) = [(S6.mk 1 2 0 2 8 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 2 8 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_276 : contrib0 (cExp 2) (S6.mk 5 4 6 9 4 0) = [(S6.mk 1 2 0 8 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 4 0 4 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 0 3 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 8 2 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_277 : contrib0 (cExp 2) (S6.mk 5 4 8 3 6 2) = [(S6.mk 1 2 2 2 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 2 2 4 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_278 : contrib0 (cExp 2) (S6.mk 5 4 10 3 2 4) = [(S6.mk 1 2 4 2 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 1 3 2 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 3 1 2 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 1 3 2 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 2 4 2 0 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 3 1 2 1 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 3 1 2 1 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_279 : contrib0 (cExp 2) (S6.mk 5 4 12 3 4 0) = [(S6.mk 1 2 6 2 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 6 2 2 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_280 : contrib0 (cExp 2) (S6.mk 5 4 14 3 0 2) = [(S6.mk 0 4 5 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 4 5 3 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 4 2 2 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_281 : contrib0 (cExp 2) (S6.mk 5 5 7 1 3 7) = [(S6.mk 1 3 1 0 1 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 1 0 1 7, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_282 : contrib0 (cExp 2) (S6.mk 5 5 7 1 9 1) = [(S6.mk 1 3 1 0 7 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 1 0 7 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_283 : contrib0 (cExp 2) (S6.mk 5 5 7 7 3 1) = [(S6.mk 1 3 1 6 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 1 2 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 4 1 1 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 1 6 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_284 : contrib0 (cExp 2) (S6.mk 5 5 9 1 5 3) = [(S6.mk 1 3 3 0 3 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 0 1 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 4 0 0 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 0 1 5 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 3 3 0 3 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 4 0 0 4 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 4 0 0 4 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_285 : contrib0 (cExp 2) (S6.mk 5 5 11 1 1 5) = [(S6.mk 0 5 2 1 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 4 2 0 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 2 1 1 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 4 2 0 0 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 4 2 0 0 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_286 : contrib0 (cExp 2) (S6.mk 5 5 13 1 3 1) = [(S6.mk 1 3 7 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 4 1 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 4 4 0 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 4 1 3 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 1 3 7 0 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 4 4 0 2 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 4 4 0 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_287 : contrib0 (cExp 2) (S6.mk 5 6 6 5 0 6) = [(S6.mk 1 6 0 0 0 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_288 : contrib0 (cExp 2) (S6.mk 5 6 6 5 6 0) = [(S6.mk 1 4 0 4 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 6 0 0 6 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 4 0 4 4 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_289 : contrib0 (cExp 2) (S6.mk 5 6 8 5 2 2) = [(S6.mk 1 4 2 4 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 6 2 0 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 4 2 4 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_290 : contrib0 (cExp 2) (S6.mk 5 6 12 5 0 0) = [(S6.mk 1 6 6 0 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_291 : contrib0 (cExp 2) (S6.mk 5 7 7 3 5 1) = [(S6.mk 1 5 1 2 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 5 1 2 3 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_292 : contrib0 (cExp 2) (S6.mk 5 7 9 3 1 3) = [(S6.mk 0 7 0 3 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 6 0 2 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 7 0 3 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 6 0 2 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 6 0 2 0 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_293 : contrib0 (cExp 2) (S6.mk 5 8 6 1 2 6) = [(S6.mk 1 6 0 0 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 6 0 0 0 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_294 : contrib0 (cExp 2) (S6.mk 5 8 6 1 8 0) = [(S6.mk 1 6 0 0 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 6 0 0 6 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_295 : contrib0 (cExp 2) (S6.mk 5 8 6 7 2 0) = [(S6.mk 1 6 0 6 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 8 0 2 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 7 0 1 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 6 0 6 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_296 : contrib0 (cExp 2) (S6.mk 5 8 8 1 4 2) = [(S6.mk 1 6 2 0 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 6 2 0 2 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_297 : contrib0 (cExp 2) (S6.mk 5 8 12 1 2 0) = [(S6.mk 1 6 6 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 6 6 0 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_298 : contrib0 (cExp 2) (S6.mk 5 9 7 5 1 1) = [(S6.mk 1 9 1 0 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_299 : contrib0 (cExp 2) (S6.mk 5 10 6 3 4 0) = [(S6.mk 1 8 0 2 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 8 0 2 2 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_300 : contrib0 (cExp 2) (S6.mk 5 10 8 3 0 2) = [] := by rfl
lemma contrib0_cExp2_301 : contrib0 (cExp 2) (S6.mk 5 11 7 1 3 1) = [(S6.mk 1 9 1 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 9 1 0 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_302 : contrib0 (cExp 2) (S6.mk 5 14 6 1 2 0) = [(S6.mk 1 12 0 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 12 0 0 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_303 : contrib0 (cExp 2) (S6.mk 6 0 7 0 4 11) = [] := by rfl
lemma contrib0_cExp2_304 : contrib0 (cExp 2) (S6.mk 6 0 7 0 10 5) = [] := by rfl
lemma contrib0_cExp2_305 : contrib0 (cExp 2) (S6.mk 6 0 7 6 4 5) = [(S6.mk 2 0 1 1 4 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_306 : contrib0 (cExp 2) (S6.mk 6 0 9 0 0 13) = [(S6.mk 1 0 0 0 0 12, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 0 0 0 12, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_307 : contrib0 (cExp 2) (S6.mk 6 0 9 0 6 7) = [(S6.mk 1 0 0 0 6 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 0 0 6 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_308 : contrib0 (cExp 2) (S6.mk 6 0 9 0 12 1) = [(S6.mk 1 0 0 0 12 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 0 0 12 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_309 : contrib0 (cExp 2) (S6.mk 6 0 9 6 0 7) = [(S6.mk 1 0 0 6 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 3 1 0 7, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 0 6 0 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_310 : contrib0 (cExp 2) (S6.mk 6 0 9 6 6 1) = [(S6.mk 1 0 0 6 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 3 1 6 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 0 6 6 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_311 : contrib0 (cExp 2) (S6.mk 6 0 9 12 0 1) = [(S6.mk 1 0 0 12 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 3 7 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 0 12 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_312 : contrib0 (cExp 2) (S6.mk 6 0 11 0 2 9) = [(S6.mk 1 0 2 0 2 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 2 0 2 8, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_313 : contrib0 (cExp 2) (S6.mk 6 0 11 0 8 3) = [(S6.mk 1 0 2 0 8 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 2 0 8 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_314 : contrib0 (cExp 2) (S6.mk 6 0 11 6 2 3) = [(S6.mk 1 0 2 6 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 5 1 2 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 2 6 2 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_315 : contrib0 (cExp 2) (S6.mk 6 0 13 0 4 5) = [(S6.mk 1 0 4 0 4 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 4 0 4 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_316 : contrib0 (cExp 2) (S6.mk 6 0 15 0 0 7) = [(S6.mk 1 0 6 0 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 6 0 0 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_317 : contrib0 (cExp 2) (S6.mk 6 0 15 0 6 1) = [(S6.mk 1 0 6 0 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 6 0 6 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_318 : contrib0 (cExp 2) (S6.mk 6 0 15 6 0 1) = [(S6.mk 1 0 6 6 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 9 1 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 6 6 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_319 : contrib0 (cExp 2) (S6.mk 6 0 17 0 2 3) = [(S6.mk 1 0 8 0 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 8 0 2 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_320 : contrib0 (cExp 2) (S6.mk 6 0 21 0 0 1) = [(S6.mk 1 0 12 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 0 12 0 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_321 : contrib0 (cExp 2) (S6.mk 6 1 6 4 7 4) = [] := by rfl
lemma contrib0_cExp2_322 : contrib0 (cExp 2) (S6.mk 6 1 8 4 3 6) = [] := by rfl
lemma contrib0_cExp2_323 : contrib0 (cExp 2) (S6.mk 6 1 8 4 9 0) = [] := by rfl
lemma contrib0_cExp2_324 : contrib0 (cExp 2) (S6.mk 6 1 8 10 3 0) = [(S6.mk 2 1 2 5 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 0 2 4 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_325 : contrib0 (cExp 2) (S6.mk 6 1 10 4 5 2) = [(S6.mk 1 1 1 4 5 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 1 3 4 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 1 4 5 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 0 1 3 4 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 0 1 3 4 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_326 : contrib0 (cExp 2) (S6.mk 6 1 12 4 1 4) = [(S6.mk 1 1 3 4 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 3 3 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 1 3 4 1 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 0 3 3 0 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 0 3 3 0 3, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 6 1 0 3 1 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_327 : contrib0 (cExp 2) (S6.mk 6 1 14 4 3 0) = [] := by rfl
lemma contrib0_cExp2_328 : contrib0 (cExp 2) (S6.mk 6 2 9 2 2 7) = [(S6.mk 2 0 3 1 0 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 2 2 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 1 1 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 2 2 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 0 3 1 0 7, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 1 1 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 1 1 6, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_329 : contrib0 (cExp 2) (S6.mk 6 2 9 2 8 1) = [(S6.mk 2 0 3 1 6 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 2 8 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 1 7 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 2 8 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 0 3 1 6 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 1 7 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 1 7 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_330 : contrib0 (cExp 2) (S6.mk 6 2 9 8 2 1) = [(S6.mk 2 0 3 7 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 8 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 7 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 2 3 3 2 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 1 3 2 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 8 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 0 3 7 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 7 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 7 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_331 : contrib0 (cExp 2) (S6.mk 6 2 15 2 2 1) = [(S6.mk 2 0 9 1 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 6 2 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 6 1 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 6 2 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 0 9 1 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 6 1 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 6 1 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_332 : contrib0 (cExp 2) (S6.mk 6 3 10 0 1 8) = [(S6.mk 1 3 1 0 1 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 3 1 0 1 7, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_333 : contrib0 (cExp 2) (S6.mk 6 3 10 6 1 2) = [(S6.mk 1 3 1 6 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 1 5 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 3 4 1 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 2 4 0 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 3 1 6 1 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 2 1 5 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 2 1 5 0 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_334 : contrib0 (cExp 2) (S6.mk 6 3 16 0 1 2) = [(S6.mk 1 3 7 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 3 7 0 1 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_335 : contrib0 (cExp 2) (S6.mk 6 4 11 4 0 3) = [(S6.mk 1 4 2 4 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 4 2 4 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_336 : contrib0 (cExp 2) (S6.mk 6 5 8 2 1 6) = [] := by rfl
lemma contrib0_cExp2_337 : contrib0 (cExp 2) (S6.mk 6 5 8 8 1 0) = [(S6.mk 2 5 2 3 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 4 2 2 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ)))))] := by rfl
lemma contrib0_cExp2_338 : contrib0 (cExp 2) (S6.mk 6 5 14 2 1 0) = [] := by rfl
lemma contrib0_cExp2_339 : contrib0 (cExp 2) (S6.mk 6 6 9 0 0 7) = [(S6.mk 1 6 0 0 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 6 0 0 0 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_340 : contrib0 (cExp 2) (S6.mk 6 6 9 6 0 1) = [(S6.mk 1 6 0 6 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 6 3 1 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 6 0 6 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_341 : contrib0 (cExp 2) (S6.mk 6 8 9 2 2 1) = [(S6.mk 2 6 3 1 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 8 0 2 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 7 0 1 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 8 0 2 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 2 6 3 1 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 7 0 1 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 4 7 0 1 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_342 : contrib0 (cExp 2) (S6.mk 7 0 6 1 6 8) = [] := by rfl
lemma contrib0_cExp2_343 : contrib0 (cExp 2) (S6.mk 7 0 6 1 12 2) = [] := by rfl
lemma contrib0_cExp2_344 : contrib0 (cExp 2) (S6.mk 7 0 6 7 6 2) = [(S6.mk 3 0 0 2 6 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_345 : contrib0 (cExp 2) (S6.mk 7 0 8 1 2 10) = [] := by rfl
lemma contrib0_cExp2_346 : contrib0 (cExp 2) (S6.mk 7 0 8 1 8 4) = [] := by rfl
lemma contrib0_cExp2_347 : contrib0 (cExp 2) (S6.mk 7 0 8 7 2 4) = [(S6.mk 3 0 2 2 2 4, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_348 : contrib0 (cExp 2) (S6.mk 7 0 10 1 4 6) = [(S6.mk 2 0 1 1 4 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 1 1 4 5, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_349 : contrib0 (cExp 2) (S6.mk 7 0 10 1 10 0) = [] := by rfl
lemma contrib0_cExp2_350 : contrib0 (cExp 2) (S6.mk 7 0 10 7 4 0) = [(S6.mk 3 0 4 2 4 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_351 : contrib0 (cExp 2) (S6.mk 7 0 12 1 0 8) = [(S6.mk 2 0 3 1 0 7, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 3 1 0 7, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 7 0 0 0 0 6, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_352 : contrib0 (cExp 2) (S6.mk 7 0 12 1 6 2) = [(S6.mk 2 0 3 1 6 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 3 1 6 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 7 0 0 0 6 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_353 : contrib0 (cExp 2) (S6.mk 7 0 12 7 0 2) = [(S6.mk 2 0 3 7 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 6 2 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 3 7 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 7 0 0 6 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_354 : contrib0 (cExp 2) (S6.mk 7 0 14 1 2 4) = [(S6.mk 2 0 5 1 2 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 0 5 1 2 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 7 0 2 0 2 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_355 : contrib0 (cExp 2) (S6.mk 7 0 16 1 4 0) = [] := by rfl
lemma contrib0_cExp2_356 : contrib0 (cExp 2) (S6.mk 7 1 9 5 1 5) = [(S6.mk 0 0 3 5 0 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 1 0 5 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 0 0 4 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 1 3 0 1 5, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 3 5 0 5, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 1 0 5 1 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 0 0 4 0 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 0 0 4 0 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_357 : contrib0 (cExp 2) (S6.mk 7 1 11 5 3 1) = [(S6.mk 0 0 5 5 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 1 2 5 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 0 2 4 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 1 5 0 3 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 0 5 5 2 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 1 2 5 3 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 0 2 4 2 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 0 2 4 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_358 : contrib0 (cExp 2) (S6.mk 7 2 6 3 2 8) = [(S6.mk 0 1 0 3 1 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 2 0 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 3 1 8, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 0 2 0 8, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_359 : contrib0 (cExp 2) (S6.mk 7 2 6 3 8 2) = [(S6.mk 0 1 0 3 7 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 2 6 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 3 7 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 0 2 6 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_360 : contrib0 (cExp 2) (S6.mk 7 2 6 9 2 2) = [(S6.mk 0 1 0 9 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 8 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 2 0 4 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 1 0 3 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 0 9 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 0 8 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_361 : contrib0 (cExp 2) (S6.mk 7 2 8 3 4 4) = [(S6.mk 0 1 2 3 3 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 2 2 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 2 3 3 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 2 2 2 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_362 : contrib0 (cExp 2) (S6.mk 7 2 10 3 6 0) = [(S6.mk 0 1 4 3 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 4 2 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 4 3 5 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 4 2 4 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_363 : contrib0 (cExp 2) (S6.mk 7 2 12 3 2 2) = [(S6.mk 0 1 6 3 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 6 2 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 2 3 3 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 1 3 2 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 1 6 3 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 2 3 3 2 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 0 6 2 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 1 3 2 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 1 3 2 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 7 2 0 2 2 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_364 : contrib0 (cExp 2) (S6.mk 7 3 7 1 1 9) = [(S6.mk 0 2 1 1 0 9, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 2 1 1 0 9, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_365 : contrib0 (cExp 2) (S6.mk 7 3 9 1 3 5) = [(S6.mk 0 2 3 1 2 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 3 0 1 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 3 0 1 3 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 2 0 0 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 3 1 2 5, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 0 1 3 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 3 0 1 5, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 2 0 0 2 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 2 0 0 2 4, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_366 : contrib0 (cExp 2) (S6.mk 7 3 11 1 5 1) = [(S6.mk 0 2 5 1 4 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 5 0 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 2 3 2 1 5 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 2 2 0 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 5 1 4 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 2 1 5 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 3 1 5 0 3 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 2 2 0 4 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 2 2 0 4 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_367 : contrib0 (cExp 2) (S6.mk 7 3 13 1 1 3) = [(S6.mk 0 2 7 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 3 4 1 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 2 4 0 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 2 7 1 0 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 3 4 1 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 2 4 0 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 2 4 0 0 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 7 3 1 0 1 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_368 : contrib0 (cExp 2) (S6.mk 7 4 6 5 4 2) = [(S6.mk 0 3 0 5 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 0 4 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 4 0 0 4 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 3 0 5 3 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 2 0 4 2 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_369 : contrib0 (cExp 2) (S6.mk 7 4 10 5 2 0) = [(S6.mk 0 3 4 5 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 4 4 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 4 4 0 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 0 3 4 5 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 2 4 4 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_370 : contrib0 (cExp 2) (S6.mk 7 5 11 3 1 1) = [(S6.mk 0 4 5 3 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 2 5 2 3 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 4 2 2 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 4 5 3 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 2 5 2 3 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 4 2 2 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 5 4 2 2 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_371 : contrib0 (cExp 2) (S6.mk 7 6 6 1 6 2) = [(S6.mk 0 5 0 1 5 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 4 0 0 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 0 1 5 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 4 0 0 4 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_372 : contrib0 (cExp 2) (S6.mk 7 6 8 1 2 4) = [(S6.mk 0 5 2 1 1 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 4 2 0 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 0 5 2 1 1 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 3 4 2 0 0 4, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_373 : contrib0 (cExp 2) (S6.mk 8 0 7 2 4 7) = [] := by rfl
lemma contrib0_cExp2_374 : contrib0 (cExp 2) (S6.mk 8 0 7 2 10 1) = [] := by rfl
lemma contrib0_cExp2_375 : contrib0 (cExp 2) (S6.mk 8 0 7 8 4 1) = [(S6.mk 4 0 1 3 4 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_376 : contrib0 (cExp 2) (S6.mk 8 1 6 6 1 6) = [(S6.mk 1 0 0 6 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 1 1 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 0 0 0 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 6 0 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_377 : contrib0 (cExp 2) (S6.mk 8 1 6 6 7 0) = [(S6.mk 1 0 0 6 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 1 7 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 0 0 6 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 6 6 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_378 : contrib0 (cExp 2) (S6.mk 8 1 6 12 1 0) = [(S6.mk 1 0 0 12 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 7 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 0 6 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 0 12 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_379 : contrib0 (cExp 2) (S6.mk 8 1 8 6 3 2) = [(S6.mk 1 0 2 6 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 2 1 3 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 2 0 2 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 2 6 2 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_380 : contrib0 (cExp 2) (S6.mk 8 1 12 6 1 0) = [(S6.mk 1 0 6 6 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 6 1 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 6 0 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 0 6 6 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_381 : contrib0 (cExp 2) (S6.mk 8 3 6 2 3 6) = [(S6.mk 1 2 0 2 2 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 1 1 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 2 2 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 1 1 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_382 : contrib0 (cExp 2) (S6.mk 8 3 6 2 9 0) = [(S6.mk 1 2 0 2 8 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 1 7 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 2 8 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 1 7 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_383 : contrib0 (cExp 2) (S6.mk 8 3 6 8 3 0) = [(S6.mk 1 2 0 8 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 1 0 7 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 3 0 3 3 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 2 0 2 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 2 0 8 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 1 0 7 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_384 : contrib0 (cExp 2) (S6.mk 8 5 6 4 5 0) = [(S6.mk 1 4 0 4 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 3 0 3 3 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 1 4 0 4 4 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 4 3 0 3 3 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_385 : contrib0 (cExp 2) (S6.mk 8 5 8 4 1 2) = [(S6.mk 1 4 2 4 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 1 4 2 4 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_386 : contrib0 (cExp 2) (S6.mk 10 0 7 4 4 3) = [] := by rfl
lemma contrib0_cExp2_387 : contrib0 (cExp 2) (S6.mk 10 0 9 4 0 5) = [(S6.mk 5 0 0 4 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 0 0 4 0 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_388 : contrib0 (cExp 2) (S6.mk 10 0 11 4 2 1) = [(S6.mk 5 0 2 4 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 0 2 4 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_389 : contrib0 (cExp 2) (S6.mk 10 1 6 2 1 8) = [(S6.mk 3 0 0 2 0 8, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 2 0 8, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_390 : contrib0 (cExp 2) (S6.mk 10 1 6 2 7 2) = [(S6.mk 3 0 0 2 6 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 0 2 6 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_391 : contrib0 (cExp 2) (S6.mk 10 1 6 8 1 2) = [(S6.mk 3 0 0 8 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 1 0 3 1 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 0 0 2 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 0 0 8 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_392 : contrib0 (cExp 2) (S6.mk 10 1 8 2 3 4) = [(S6.mk 3 0 2 2 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 2 2 2 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_393 : contrib0 (cExp 2) (S6.mk 10 1 10 2 5 0) = [(S6.mk 3 0 4 2 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 0 4 2 4 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_394 : contrib0 (cExp 2) (S6.mk 10 1 12 2 1 2) = [(S6.mk 3 0 6 2 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 1 3 2 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 0 3 1 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 0 6 2 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 1 3 2 1 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 8 0 3 1 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 8 0 3 1 0 1, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 10 1 0 1 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_395 : contrib0 (cExp 2) (S6.mk 10 2 7 0 0 9) = [] := by rfl
lemma contrib0_cExp2_396 : contrib0 (cExp 2) (S6.mk 10 2 7 0 6 3) = [(S6.mk 3 1 1 0 5 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 1 0 5 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_397 : contrib0 (cExp 2) (S6.mk 10 2 7 6 0 3) = [(S6.mk 6 2 1 1 0 3, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_398 : contrib0 (cExp 2) (S6.mk 10 2 9 0 2 5) = [(S6.mk 3 1 3 0 1 5, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 2 0 0 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 3 0 1 5, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 2 0 0 2 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_399 : contrib0 (cExp 2) (S6.mk 10 2 11 0 4 1) = [(S6.mk 3 1 5 0 3 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 2 2 0 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 1 5 0 3 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 5 2 2 0 4 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_400 : contrib0 (cExp 2) (S6.mk 10 3 6 4 3 2) = [(S6.mk 3 2 0 4 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 1 0 3 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 2 0 4 2 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 6 1 0 3 1 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_401 : contrib0 (cExp 2) (S6.mk 10 3 10 4 1 0) = [(S6.mk 3 2 4 4 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 2 4 4 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_402 : contrib0 (cExp 2) (S6.mk 10 4 7 2 2 3) = [(S6.mk 3 3 1 2 1 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 2 1 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 3 3 1 2 1 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 6 2 1 1 0 3, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_403 : contrib0 (cExp 2) (S6.mk 10 4 11 2 0 1) = [(S6.mk 5 4 2 2 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 4 2 2 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_404 : contrib0 (cExp 2) (S6.mk 10 5 6 0 5 2) = [(S6.mk 3 4 0 0 4 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 4 0 0 4 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_405 : contrib0 (cExp 2) (S6.mk 10 5 8 0 1 4) = [(S6.mk 3 4 2 0 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 4 2 0 0 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_406 : contrib0 (cExp 2) (S6.mk 10 5 10 0 3 0) = [(S6.mk 3 4 4 0 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 4 4 0 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_407 : contrib0 (cExp 2) (S6.mk 10 7 6 2 1 2) = [(S6.mk 3 6 0 2 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 3 6 0 2 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_408 : contrib0 (cExp 2) (S6.mk 10 8 7 0 0 3) = [] := by rfl
lemma contrib0_cExp2_409 : contrib0 (cExp 2) (S6.mk 11 0 6 5 0 6) = [(S6.mk 7 0 0 0 0 6, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_410 : contrib0 (cExp 2) (S6.mk 11 0 6 5 6 0) = [(S6.mk 7 0 0 0 6 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_411 : contrib0 (cExp 2) (S6.mk 11 0 6 11 0 0) = [(S6.mk 7 0 0 6 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_412 : contrib0 (cExp 2) (S6.mk 11 1 7 3 5 1) = [(S6.mk 4 0 1 3 4 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 0 1 3 4 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_413 : contrib0 (cExp 2) (S6.mk 11 1 9 3 1 3) = [(S6.mk 4 0 3 3 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 1 0 3 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 0 0 2 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 0 3 3 0 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 6 1 0 3 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 9 0 0 2 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 9 0 0 2 0 2, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_414 : contrib0 (cExp 2) (S6.mk 11 2 6 1 2 6) = [(S6.mk 4 1 0 1 1 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 0 0 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 1 0 1 1 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 7 0 0 0 0 6, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_415 : contrib0 (cExp 2) (S6.mk 11 2 6 1 8 0) = [(S6.mk 4 1 0 1 7 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 0 0 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 1 0 1 7 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 7 0 0 0 6 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_416 : contrib0 (cExp 2) (S6.mk 11 2 6 7 2 0) = [(S6.mk 4 1 0 7 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 0 6 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 7 2 0 2 2 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 1 0 1 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 1 0 7 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 7 0 0 6 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_417 : contrib0 (cExp 2) (S6.mk 11 2 8 1 4 2) = [(S6.mk 4 1 2 1 3 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 2 0 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 1 2 1 3 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 7 0 2 0 2 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_418 : contrib0 (cExp 2) (S6.mk 11 2 10 1 0 4) = [(S6.mk 6 2 1 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 2 1 1 0 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_419 : contrib0 (cExp 2) (S6.mk 11 2 12 1 2 0) = [(S6.mk 4 1 6 1 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 6 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 1 6 1 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 7 0 6 0 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_420 : contrib0 (cExp 2) (S6.mk 11 3 7 5 1 1) = [(S6.mk 4 2 1 5 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 3 1 0 1 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 4 2 1 5 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_421 : contrib0 (cExp 2) (S6.mk 11 4 8 3 0 2) = [] := by rfl
lemma contrib0_cExp2_422 : contrib0 (cExp 2) (S6.mk 11 5 7 1 3 1) = [(S6.mk 4 4 1 1 2 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 3 1 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 4 1 1 2 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 7 3 1 0 1 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_423 : contrib0 (cExp 2) (S6.mk 11 6 6 5 0 0) = [(S6.mk 7 6 0 0 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_424 : contrib0 (cExp 2) (S6.mk 11 8 6 1 2 0) = [(S6.mk 4 7 0 1 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 6 0 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 4 7 0 1 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 7 6 0 0 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_425 : contrib0 (cExp 2) (S6.mk 12 0 1 0 4 11) = [] := by rfl
lemma contrib0_cExp2_426 : contrib0 (cExp 2) (S6.mk 12 0 1 0 10 5) = [] := by rfl
lemma contrib0_cExp2_427 : contrib0 (cExp 2) (S6.mk 12 0 1 6 4 5) = [] := by rfl
lemma contrib0_cExp2_428 : contrib0 (cExp 2) (S6.mk 12 0 3 0 0 13) = [] := by rfl
lemma contrib0_cExp2_429 : contrib0 (cExp 2) (S6.mk 12 0 3 0 6 7) = [] := by rfl
lemma contrib0_cExp2_430 : contrib0 (cExp 2) (S6.mk 12 0 3 0 12 1) = [] := by rfl
lemma contrib0_cExp2_431 : contrib0 (cExp 2) (S6.mk 12 0 3 6 0 7) = [] := by rfl
lemma contrib0_cExp2_432 : contrib0 (cExp 2) (S6.mk 12 0 3 6 6 1) = [] := by rfl
lemma contrib0_cExp2_433 : contrib0 (cExp 2) (S6.mk 12 0 3 12 0 1) = [] := by rfl
lemma contrib0_cExp2_434 : contrib0 (cExp 2) (S6.mk 12 0 5 0 2 9) = [] := by rfl
lemma contrib0_cExp2_435 : contrib0 (cExp 2) (S6.mk 12 0 5 0 8 3) = [] := by rfl
lemma contrib0_cExp2_436 : contrib0 (cExp 2) (S6.mk 12 0 5 6 2 3) = [] := by rfl
lemma contrib0_cExp2_437 : contrib0 (cExp 2) (S6.mk 12 0 7 0 4 5) = [] := by rfl
lemma contrib0_cExp2_438 : contrib0 (cExp 2) (S6.mk 12 0 9 0 0 7) = [(S6.mk 7 0 0 0 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 0 0 0 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_439 : contrib0 (cExp 2) (S6.mk 12 0 9 0 6 1) = [(S6.mk 7 0 0 0 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 0 0 6 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_440 : contrib0 (cExp 2) (S6.mk 12 0 9 6 0 1) = [(S6.mk 7 0 0 6 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 0 3 1 0 1, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 0 6 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_441 : contrib0 (cExp 2) (S6.mk 12 0 11 0 2 3) = [(S6.mk 7 0 2 0 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 2 0 2 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_442 : contrib0 (cExp 2) (S6.mk 12 0 15 0 0 1) = [(S6.mk 7 0 6 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 6 0 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_443 : contrib0 (cExp 2) (S6.mk 12 1 0 4 1 10) = [] := by rfl
lemma contrib0_cExp2_444 : contrib0 (cExp 2) (S6.mk 12 1 0 4 7 4) = [] := by rfl
lemma contrib0_cExp2_445 : contrib0 (cExp 2) (S6.mk 12 1 2 4 3 6) = [] := by rfl
lemma contrib0_cExp2_446 : contrib0 (cExp 2) (S6.mk 12 1 2 4 9 0) = [] := by rfl
lemma contrib0_cExp2_447 : contrib0 (cExp 2) (S6.mk 12 1 2 10 3 0) = [] := by rfl
lemma contrib0_cExp2_448 : contrib0 (cExp 2) (S6.mk 12 1 4 4 5 2) = [] := by rfl
lemma contrib0_cExp2_449 : contrib0 (cExp 2) (S6.mk 12 1 6 4 1 4) = [(S6.mk 5 0 0 4 0 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 0 0 4 0 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_450 : contrib0 (cExp 2) (S6.mk 12 1 8 4 3 0) = [(S6.mk 5 0 2 4 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 0 2 4 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_451 : contrib0 (cExp 2) (S6.mk 12 2 1 2 0 11) = [] := by rfl
lemma contrib0_cExp2_452 : contrib0 (cExp 2) (S6.mk 12 2 3 2 2 7) = [] := by rfl
lemma contrib0_cExp2_453 : contrib0 (cExp 2) (S6.mk 12 2 3 2 8 1) = [] := by rfl
lemma contrib0_cExp2_454 : contrib0 (cExp 2) (S6.mk 12 2 3 8 2 1) = [] := by rfl
lemma contrib0_cExp2_455 : contrib0 (cExp 2) (S6.mk 12 2 5 2 4 3) = [] := by rfl
lemma contrib0_cExp2_456 : contrib0 (cExp 2) (S6.mk 12 2 9 2 2 1) = [(S6.mk 5 1 3 2 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 0 3 1 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 7 2 0 2 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 1 0 1 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 5 1 3 2 1 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 7 2 0 2 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 8 0 3 1 0 1, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 10 1 0 1 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 10 1 0 1 1 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_457 : contrib0 (cExp 2) (S6.mk 12 3 0 0 3 10) = [] := by rfl
lemma contrib0_cExp2_458 : contrib0 (cExp 2) (S6.mk 12 3 0 0 9 4) = [] := by rfl
lemma contrib0_cExp2_459 : contrib0 (cExp 2) (S6.mk 12 3 0 6 3 4) = [] := by rfl
lemma contrib0_cExp2_460 : contrib0 (cExp 2) (S6.mk 12 3 2 0 5 6) = [] := by rfl
lemma contrib0_cExp2_461 : contrib0 (cExp 2) (S6.mk 12 3 2 0 11 0) = [] := by rfl
lemma contrib0_cExp2_462 : contrib0 (cExp 2) (S6.mk 12 3 2 6 5 0) = [] := by rfl
lemma contrib0_cExp2_463 : contrib0 (cExp 2) (S6.mk 12 3 4 0 1 8) = [] := by rfl
lemma contrib0_cExp2_464 : contrib0 (cExp 2) (S6.mk 12 3 4 0 7 2) = [] := by rfl
lemma contrib0_cExp2_465 : contrib0 (cExp 2) (S6.mk 12 3 4 6 1 2) = [] := by rfl
lemma contrib0_cExp2_466 : contrib0 (cExp 2) (S6.mk 12 3 6 0 3 4) = [(S6.mk 5 2 0 0 2 4, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 2 0 0 2 4, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_467 : contrib0 (cExp 2) (S6.mk 12 3 8 0 5 0) = [(S6.mk 5 2 2 0 4 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 2 2 0 4 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_468 : contrib0 (cExp 2) (S6.mk 12 3 10 0 1 2) = [(S6.mk 5 2 4 0 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 3 1 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 2 4 0 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 7 3 1 0 1 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_469 : contrib0 (cExp 2) (S6.mk 12 4 1 4 2 5) = [] := by rfl
lemma contrib0_cExp2_470 : contrib0 (cExp 2) (S6.mk 12 4 3 4 4 1) = [] := by rfl
lemma contrib0_cExp2_471 : contrib0 (cExp 2) (S6.mk 12 4 5 4 0 3) = [] := by rfl
lemma contrib0_cExp2_472 : contrib0 (cExp 2) (S6.mk 12 5 0 2 5 4) = [] := by rfl
lemma contrib0_cExp2_473 : contrib0 (cExp 2) (S6.mk 12 5 2 2 1 6) = [] := by rfl
lemma contrib0_cExp2_474 : contrib0 (cExp 2) (S6.mk 12 5 2 2 7 0) = [] := by rfl
lemma contrib0_cExp2_475 : contrib0 (cExp 2) (S6.mk 12 5 2 8 1 0) = [] := by rfl
lemma contrib0_cExp2_476 : contrib0 (cExp 2) (S6.mk 12 5 4 2 3 2) = [] := by rfl
lemma contrib0_cExp2_477 : contrib0 (cExp 2) (S6.mk 12 5 8 2 1 0) = [(S6.mk 5 4 2 2 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 5 4 2 2 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_478 : contrib0 (cExp 2) (S6.mk 12 6 1 0 4 5) = [] := by rfl
lemma contrib0_cExp2_479 : contrib0 (cExp 2) (S6.mk 12 6 3 0 0 7) = [] := by rfl
lemma contrib0_cExp2_480 : contrib0 (cExp 2) (S6.mk 12 6 3 0 6 1) = [] := by rfl
lemma contrib0_cExp2_481 : contrib0 (cExp 2) (S6.mk 12 6 3 6 0 1) = [] := by rfl
lemma contrib0_cExp2_482 : contrib0 (cExp 2) (S6.mk 12 6 5 0 2 3) = [] := by rfl
lemma contrib0_cExp2_483 : contrib0 (cExp 2) (S6.mk 12 6 9 0 0 1) = [(S6.mk 7 6 0 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 6 0 0 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_484 : contrib0 (cExp 2) (S6.mk 12 7 0 4 1 4) = [] := by rfl
lemma contrib0_cExp2_485 : contrib0 (cExp 2) (S6.mk 12 7 2 4 3 0) = [] := by rfl
lemma contrib0_cExp2_486 : contrib0 (cExp 2) (S6.mk 12 8 1 2 0 5) = [] := by rfl
lemma contrib0_cExp2_487 : contrib0 (cExp 2) (S6.mk 12 8 3 2 2 1) = [] := by rfl
lemma contrib0_cExp2_488 : contrib0 (cExp 2) (S6.mk 12 9 0 0 3 4) = [] := by rfl
lemma contrib0_cExp2_489 : contrib0 (cExp 2) (S6.mk 12 9 2 0 5 0) = [] := by rfl
lemma contrib0_cExp2_490 : contrib0 (cExp 2) (S6.mk 12 9 4 0 1 2) = [] := by rfl
lemma contrib0_cExp2_491 : contrib0 (cExp 2) (S6.mk 12 11 2 2 1 0) = [] := by rfl
lemma contrib0_cExp2_492 : contrib0 (cExp 2) (S6.mk 12 12 3 0 0 1) = [] := by rfl
lemma contrib0_cExp2_493 : contrib0 (cExp 2) (S6.mk 13 0 0 1 6 8) = [] := by rfl
lemma contrib0_cExp2_494 : contrib0 (cExp 2) (S6.mk 13 0 0 1 12 2) = [] := by rfl
lemma contrib0_cExp2_495 : contrib0 (cExp 2) (S6.mk 13 0 0 7 0 8) = [] := by rfl
lemma contrib0_cExp2_496 : contrib0 (cExp 2) (S6.mk 13 0 0 7 6 2) = [] := by rfl
lemma contrib0_cExp2_497 : contrib0 (cExp 2) (S6.mk 13 0 2 1 2 10) = [] := by rfl
lemma contrib0_cExp2_498 : contrib0 (cExp 2) (S6.mk 13 0 2 1 8 4) = [] := by rfl
lemma contrib0_cExp2_499 : contrib0 (cExp 2) (S6.mk 13 0 2 7 2 4) = [] := by rfl
lemma contrib0_cExp2_500 : contrib0 (cExp 2) (S6.mk 13 0 4 1 4 6) = [] := by rfl
lemma contrib0_cExp2_501 : contrib0 (cExp 2) (S6.mk 13 0 4 1 10 0) = [] := by rfl
lemma contrib0_cExp2_502 : contrib0 (cExp 2) (S6.mk 13 0 4 7 4 0) = [] := by rfl
lemma contrib0_cExp2_503 : contrib0 (cExp 2) (S6.mk 13 0 6 1 0 8) = [] := by rfl
lemma contrib0_cExp2_504 : contrib0 (cExp 2) (S6.mk 13 0 6 1 6 2) = [] := by rfl
lemma contrib0_cExp2_505 : contrib0 (cExp 2) (S6.mk 13 0 6 7 0 2) = [(S6.mk 9 0 0 2 0 2, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_506 : contrib0 (cExp 2) (S6.mk 13 0 8 1 2 4) = [] := by rfl
lemma contrib0_cExp2_507 : contrib0 (cExp 2) (S6.mk 13 0 10 1 4 0) = [] := by rfl
lemma contrib0_cExp2_508 : contrib0 (cExp 2) (S6.mk 13 0 12 1 0 2) = [(S6.mk 8 0 3 1 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 8 0 3 1 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 13 0 0 0 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_509 : contrib0 (cExp 2) (S6.mk 13 1 1 5 5 3) = [] := by rfl
lemma contrib0_cExp2_510 : contrib0 (cExp 2) (S6.mk 13 1 3 5 1 5) = [] := by rfl
lemma contrib0_cExp2_511 : contrib0 (cExp 2) (S6.mk 13 1 5 5 3 1) = [] := by rfl
lemma contrib0_cExp2_512 : contrib0 (cExp 2) (S6.mk 13 2 0 3 2 8) = [] := by rfl
lemma contrib0_cExp2_513 : contrib0 (cExp 2) (S6.mk 13 2 0 3 8 2) = [] := by rfl
lemma contrib0_cExp2_514 : contrib0 (cExp 2) (S6.mk 13 2 0 9 2 2) = [] := by rfl
lemma contrib0_cExp2_515 : contrib0 (cExp 2) (S6.mk 13 2 2 3 4 4) = [] := by rfl
lemma contrib0_cExp2_516 : contrib0 (cExp 2) (S6.mk 13 2 4 3 0 6) = [] := by rfl
lemma contrib0_cExp2_517 : contrib0 (cExp 2) (S6.mk 13 2 4 3 6 0) = [] := by rfl
lemma contrib0_cExp2_518 : contrib0 (cExp 2) (S6.mk 13 2 4 9 0 0) = [] := by rfl
lemma contrib0_cExp2_519 : contrib0 (cExp 2) (S6.mk 13 2 6 3 2 2) = [(S6.mk 6 1 0 3 1 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 0 0 2 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 6 1 0 3 1 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 9 0 0 2 0 2, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_520 : contrib0 (cExp 2) (S6.mk 13 2 10 3 0 0) = [] := by rfl
lemma contrib0_cExp2_521 : contrib0 (cExp 2) (S6.mk 13 3 1 1 1 9) = [] := by rfl
lemma contrib0_cExp2_522 : contrib0 (cExp 2) (S6.mk 13 3 1 1 7 3) = [] := by rfl
lemma contrib0_cExp2_523 : contrib0 (cExp 2) (S6.mk 13 3 1 7 1 3) = [] := by rfl
lemma contrib0_cExp2_524 : contrib0 (cExp 2) (S6.mk 13 3 3 1 3 5) = [] := by rfl
lemma contrib0_cExp2_525 : contrib0 (cExp 2) (S6.mk 13 3 5 1 5 1) = [] := by rfl
lemma contrib0_cExp2_526 : contrib0 (cExp 2) (S6.mk 13 3 7 1 1 3) = [(S6.mk 6 2 1 1 0 3, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 6 2 1 1 0 3, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_527 : contrib0 (cExp 2) (S6.mk 13 4 0 5 4 2) = [] := by rfl
lemma contrib0_cExp2_528 : contrib0 (cExp 2) (S6.mk 13 4 2 5 0 4) = [] := by rfl
lemma contrib0_cExp2_529 : contrib0 (cExp 2) (S6.mk 13 4 4 5 2 0) = [] := by rfl
lemma contrib0_cExp2_530 : contrib0 (cExp 2) (S6.mk 13 5 1 3 3 3) = [] := by rfl
lemma contrib0_cExp2_531 : contrib0 (cExp 2) (S6.mk 13 5 5 3 1 1) = [] := by rfl
lemma contrib0_cExp2_532 : contrib0 (cExp 2) (S6.mk 13 6 0 1 0 8) = [] := by rfl
lemma contrib0_cExp2_533 : contrib0 (cExp 2) (S6.mk 13 6 0 1 6 2) = [] := by rfl
lemma contrib0_cExp2_534 : contrib0 (cExp 2) (S6.mk 13 6 0 7 0 2) = [] := by rfl
lemma contrib0_cExp2_535 : contrib0 (cExp 2) (S6.mk 13 6 2 1 2 4) = [] := by rfl
lemma contrib0_cExp2_536 : contrib0 (cExp 2) (S6.mk 13 6 4 1 4 0) = [] := by rfl
lemma contrib0_cExp2_537 : contrib0 (cExp 2) (S6.mk 13 6 6 1 0 2) = [] := by rfl
lemma contrib0_cExp2_538 : contrib0 (cExp 2) (S6.mk 13 8 0 3 2 2) = [] := by rfl
lemma contrib0_cExp2_539 : contrib0 (cExp 2) (S6.mk 13 8 4 3 0 0) = [] := by rfl
lemma contrib0_cExp2_540 : contrib0 (cExp 2) (S6.mk 13 9 1 1 1 3) = [] := by rfl
lemma contrib0_cExp2_541 : contrib0 (cExp 2) (S6.mk 13 12 0 1 0 2) = [] := by rfl
lemma contrib0_cExp2_542 : contrib0 (cExp 2) (S6.mk 14 0 1 2 4 7) = [] := by rfl
lemma contrib0_cExp2_543 : contrib0 (cExp 2) (S6.mk 14 0 1 2 10 1) = [] := by rfl
lemma contrib0_cExp2_544 : contrib0 (cExp 2) (S6.mk 14 0 1 8 4 1) = [] := by rfl
lemma contrib0_cExp2_545 : contrib0 (cExp 2) (S6.mk 14 0 3 2 0 9) = [] := by rfl
lemma contrib0_cExp2_546 : contrib0 (cExp 2) (S6.mk 14 0 3 2 6 3) = [] := by rfl
lemma contrib0_cExp2_547 : contrib0 (cExp 2) (S6.mk 14 0 3 8 0 3) = [] := by rfl
lemma contrib0_cExp2_548 : contrib0 (cExp 2) (S6.mk 14 0 5 2 2 5) = [] := by rfl
lemma contrib0_cExp2_549 : contrib0 (cExp 2) (S6.mk 14 0 7 2 4 1) = [] := by rfl
lemma contrib0_cExp2_550 : contrib0 (cExp 2) (S6.mk 14 0 9 2 0 3) = [(S6.mk 9 0 0 2 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 0 0 2 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_551 : contrib0 (cExp 2) (S6.mk 14 1 0 0 1 12) = [] := by rfl
lemma contrib0_cExp2_552 : contrib0 (cExp 2) (S6.mk 14 1 0 0 7 6) = [] := by rfl
lemma contrib0_cExp2_553 : contrib0 (cExp 2) (S6.mk 14 1 0 0 13 0) = [] := by rfl
lemma contrib0_cExp2_554 : contrib0 (cExp 2) (S6.mk 14 1 0 6 1 6) = [] := by rfl
lemma contrib0_cExp2_555 : contrib0 (cExp 2) (S6.mk 14 1 0 6 7 0) = [] := by rfl
lemma contrib0_cExp2_556 : contrib0 (cExp 2) (S6.mk 14 1 0 12 1 0) = [] := by rfl
lemma contrib0_cExp2_557 : contrib0 (cExp 2) (S6.mk 14 1 2 0 3 8) = [] := by rfl
lemma contrib0_cExp2_558 : contrib0 (cExp 2) (S6.mk 14 1 2 0 9 2) = [] := by rfl
lemma contrib0_cExp2_559 : contrib0 (cExp 2) (S6.mk 14 1 2 6 3 2) = [] := by rfl
lemma contrib0_cExp2_560 : contrib0 (cExp 2) (S6.mk 14 1 4 0 5 4) = [] := by rfl
lemma contrib0_cExp2_561 : contrib0 (cExp 2) (S6.mk 14 1 6 0 1 6) = [(S6.mk 7 0 0 0 0 6, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 0 0 0 6, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_562 : contrib0 (cExp 2) (S6.mk 14 1 6 0 7 0) = [(S6.mk 7 0 0 0 6 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 0 0 6 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_563 : contrib0 (cExp 2) (S6.mk 14 1 6 6 1 0) = [(S6.mk 7 0 0 6 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 1 0 1 1 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 13 0 0 0 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 7 0 0 6 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_564 : contrib0 (cExp 2) (S6.mk 14 1 8 0 3 2) = [(S6.mk 7 0 2 0 2 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 2 0 2 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_565 : contrib0 (cExp 2) (S6.mk 14 1 12 0 1 0) = [(S6.mk 7 0 6 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 0 6 0 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_566 : contrib0 (cExp 2) (S6.mk 14 2 1 4 0 7) = [] := by rfl
lemma contrib0_cExp2_567 : contrib0 (cExp 2) (S6.mk 14 2 1 4 6 1) = [] := by rfl
lemma contrib0_cExp2_568 : contrib0 (cExp 2) (S6.mk 14 2 1 10 0 1) = [] := by rfl
lemma contrib0_cExp2_569 : contrib0 (cExp 2) (S6.mk 14 2 3 4 2 3) = [] := by rfl
lemma contrib0_cExp2_570 : contrib0 (cExp 2) (S6.mk 14 2 7 4 0 1) = [] := by rfl
lemma contrib0_cExp2_571 : contrib0 (cExp 2) (S6.mk 14 3 0 2 3 6) = [] := by rfl
lemma contrib0_cExp2_572 : contrib0 (cExp 2) (S6.mk 14 3 0 2 9 0) = [] := by rfl
lemma contrib0_cExp2_573 : contrib0 (cExp 2) (S6.mk 14 3 0 8 3 0) = [] := by rfl
lemma contrib0_cExp2_574 : contrib0 (cExp 2) (S6.mk 14 3 2 2 5 2) = [] := by rfl
lemma contrib0_cExp2_575 : contrib0 (cExp 2) (S6.mk 14 3 4 2 1 4) = [] := by rfl
lemma contrib0_cExp2_576 : contrib0 (cExp 2) (S6.mk 14 3 6 2 3 0) = [(S6.mk 7 2 0 2 2 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 1 0 1 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 7 2 0 2 2 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 10 1 0 1 1 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_577 : contrib0 (cExp 2) (S6.mk 14 4 1 0 2 7) = [] := by rfl
lemma contrib0_cExp2_578 : contrib0 (cExp 2) (S6.mk 14 4 1 0 8 1) = [] := by rfl
lemma contrib0_cExp2_579 : contrib0 (cExp 2) (S6.mk 14 4 1 6 2 1) = [] := by rfl
lemma contrib0_cExp2_580 : contrib0 (cExp 2) (S6.mk 14 4 3 0 4 3) = [] := by rfl
lemma contrib0_cExp2_581 : contrib0 (cExp 2) (S6.mk 14 4 5 0 0 5) = [] := by rfl
lemma contrib0_cExp2_582 : contrib0 (cExp 2) (S6.mk 14 4 7 0 2 1) = [(S6.mk 7 3 1 0 1 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 3 1 0 1 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_583 : contrib0 (cExp 2) (S6.mk 14 5 0 4 5 0) = [] := by rfl
lemma contrib0_cExp2_584 : contrib0 (cExp 2) (S6.mk 14 5 2 4 1 2) = [] := by rfl
lemma contrib0_cExp2_585 : contrib0 (cExp 2) (S6.mk 14 6 1 2 4 1) = [] := by rfl
lemma contrib0_cExp2_586 : contrib0 (cExp 2) (S6.mk 14 6 3 2 0 3) = [] := by rfl
lemma contrib0_cExp2_587 : contrib0 (cExp 2) (S6.mk 14 7 0 0 1 6) = [] := by rfl
lemma contrib0_cExp2_588 : contrib0 (cExp 2) (S6.mk 14 7 0 0 7 0) = [] := by rfl
lemma contrib0_cExp2_589 : contrib0 (cExp 2) (S6.mk 14 7 0 6 1 0) = [] := by rfl
lemma contrib0_cExp2_590 : contrib0 (cExp 2) (S6.mk 14 7 2 0 3 2) = [] := by rfl
lemma contrib0_cExp2_591 : contrib0 (cExp 2) (S6.mk 14 7 6 0 1 0) = [(S6.mk 7 6 0 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 7 6 0 0 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_592 : contrib0 (cExp 2) (S6.mk 14 8 1 4 0 1) = [] := by rfl
lemma contrib0_cExp2_593 : contrib0 (cExp 2) (S6.mk 14 9 0 2 3 0) = [] := by rfl
lemma contrib0_cExp2_594 : contrib0 (cExp 2) (S6.mk 14 10 1 0 2 1) = [] := by rfl
lemma contrib0_cExp2_595 : contrib0 (cExp 2) (S6.mk 14 13 0 0 1 0) = [] := by rfl
lemma contrib0_cExp2_596 : contrib0 (cExp 2) (S6.mk 15 0 0 3 0 10) = [] := by rfl
lemma contrib0_cExp2_597 : contrib0 (cExp 2) (S6.mk 15 0 0 3 6 4) = [] := by rfl
lemma contrib0_cExp2_598 : contrib0 (cExp 2) (S6.mk 15 0 2 3 2 6) = [] := by rfl
lemma contrib0_cExp2_599 : contrib0 (cExp 2) (S6.mk 15 0 2 3 8 0) = [] := by rfl
lemma contrib0_cExp2_600 : contrib0 (cExp 2) (S6.mk 15 0 2 9 2 0) = [] := by rfl
lemma contrib0_cExp2_601 : contrib0 (cExp 2) (S6.mk 15 0 4 3 4 2) = [] := by rfl
lemma contrib0_cExp2_602 : contrib0 (cExp 2) (S6.mk 15 0 6 3 0 4) = [] := by rfl
lemma contrib0_cExp2_603 : contrib0 (cExp 2) (S6.mk 15 0 8 3 2 0) = [] := by rfl
lemma contrib0_cExp2_604 : contrib0 (cExp 2) (S6.mk 15 1 1 1 5 5) = [] := by rfl
lemma contrib0_cExp2_605 : contrib0 (cExp 2) (S6.mk 15 1 3 1 1 7) = [] := by rfl
lemma contrib0_cExp2_606 : contrib0 (cExp 2) (S6.mk 15 1 3 1 7 1) = [] := by rfl
lemma contrib0_cExp2_607 : contrib0 (cExp 2) (S6.mk 15 1 3 7 1 1) = [] := by rfl
lemma contrib0_cExp2_608 : contrib0 (cExp 2) (S6.mk 15 1 5 1 3 3) = [] := by rfl
lemma contrib0_cExp2_609 : contrib0 (cExp 2) (S6.mk 15 1 9 1 1 1) = [(S6.mk 8 0 3 1 0 1, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 10 1 0 1 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 13 0 0 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 8 0 3 1 0 1, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 10 1 0 1 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 13 0 0 0 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ))))), (S6.mk 13 0 0 0 0 0, (((-1) * ((1 / 2 : ℂ) * (1 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_610 : contrib0 (cExp 2) (S6.mk 15 2 0 5 2 4) = [] := by rfl
lemma contrib0_cExp2_611 : contrib0 (cExp 2) (S6.mk 15 2 2 5 4 0) = [] := by rfl
lemma contrib0_cExp2_612 : contrib0 (cExp 2) (S6.mk 15 2 4 5 0 2) = [] := by rfl
lemma contrib0_cExp2_613 : contrib0 (cExp 2) (S6.mk 15 3 1 3 1 5) = [] := by rfl
lemma contrib0_cExp2_614 : contrib0 (cExp 2) (S6.mk 15 3 3 3 3 1) = [] := by rfl
lemma contrib0_cExp2_615 : contrib0 (cExp 2) (S6.mk 15 4 0 1 4 4) = [] := by rfl
lemma contrib0_cExp2_616 : contrib0 (cExp 2) (S6.mk 15 4 2 1 0 6) = [] := by rfl
lemma contrib0_cExp2_617 : contrib0 (cExp 2) (S6.mk 15 4 2 1 6 0) = [] := by rfl
lemma contrib0_cExp2_618 : contrib0 (cExp 2) (S6.mk 15 4 2 7 0 0) = [] := by rfl
lemma contrib0_cExp2_619 : contrib0 (cExp 2) (S6.mk 15 4 4 1 2 2) = [] := by rfl
lemma contrib0_cExp2_620 : contrib0 (cExp 2) (S6.mk 15 4 8 1 0 0) = [] := by rfl
lemma contrib0_cExp2_621 : contrib0 (cExp 2) (S6.mk 15 6 0 3 0 4) = [] := by rfl
lemma contrib0_cExp2_622 : contrib0 (cExp 2) (S6.mk 15 6 2 3 2 0) = [] := by rfl
lemma contrib0_cExp2_623 : contrib0 (cExp 2) (S6.mk 15 7 3 1 1 1) = [] := by rfl
lemma contrib0_cExp2_624 : contrib0 (cExp 2) (S6.mk 15 10 2 1 0 0) = [] := by rfl
lemma contrib0_cExp2_625 : contrib0 (cExp 2) (S6.mk 16 0 1 4 4 3) = [] := by rfl
lemma contrib0_cExp2_626 : contrib0 (cExp 2) (S6.mk 16 0 3 4 0 5) = [] := by rfl
lemma contrib0_cExp2_627 : contrib0 (cExp 2) (S6.mk 16 0 5 4 2 1) = [] := by rfl
lemma contrib0_cExp2_628 : contrib0 (cExp 2) (S6.mk 16 1 0 2 1 8) = [] := by rfl
lemma contrib0_cExp2_629 : contrib0 (cExp 2) (S6.mk 16 1 0 2 7 2) = [] := by rfl
lemma contrib0_cExp2_630 : contrib0 (cExp 2) (S6.mk 16 1 0 8 1 2) = [] := by rfl
lemma contrib0_cExp2_631 : contrib0 (cExp 2) (S6.mk 16 1 2 2 3 4) = [] := by rfl
lemma contrib0_cExp2_632 : contrib0 (cExp 2) (S6.mk 16 1 4 2 5 0) = [] := by rfl
lemma contrib0_cExp2_633 : contrib0 (cExp 2) (S6.mk 16 1 6 2 1 2) = [(S6.mk 9 0 0 2 0 2, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 9 0 0 2 0 2, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_634 : contrib0 (cExp 2) (S6.mk 16 2 1 0 0 9) = [] := by rfl
lemma contrib0_cExp2_635 : contrib0 (cExp 2) (S6.mk 16 2 1 0 6 3) = [] := by rfl
lemma contrib0_cExp2_636 : contrib0 (cExp 2) (S6.mk 16 2 1 6 0 3) = [] := by rfl
lemma contrib0_cExp2_637 : contrib0 (cExp 2) (S6.mk 16 2 3 0 2 5) = [] := by rfl
lemma contrib0_cExp2_638 : contrib0 (cExp 2) (S6.mk 16 2 5 0 4 1) = [] := by rfl
lemma contrib0_cExp2_639 : contrib0 (cExp 2) (S6.mk 16 2 7 0 0 3) = [] := by rfl
lemma contrib0_cExp2_640 : contrib0 (cExp 2) (S6.mk 16 3 0 4 3 2) = [] := by rfl
lemma contrib0_cExp2_641 : contrib0 (cExp 2) (S6.mk 16 3 4 4 1 0) = [] := by rfl
lemma contrib0_cExp2_642 : contrib0 (cExp 2) (S6.mk 16 4 1 2 2 3) = [] := by rfl
lemma contrib0_cExp2_643 : contrib0 (cExp 2) (S6.mk 16 4 5 2 0 1) = [] := by rfl
lemma contrib0_cExp2_644 : contrib0 (cExp 2) (S6.mk 16 5 0 0 5 2) = [] := by rfl
lemma contrib0_cExp2_645 : contrib0 (cExp 2) (S6.mk 16 5 2 0 1 4) = [] := by rfl
lemma contrib0_cExp2_646 : contrib0 (cExp 2) (S6.mk 16 5 4 0 3 0) = [] := by rfl
lemma contrib0_cExp2_647 : contrib0 (cExp 2) (S6.mk 16 7 0 2 1 2) = [] := by rfl
lemma contrib0_cExp2_648 : contrib0 (cExp 2) (S6.mk 16 8 1 0 0 3) = [] := by rfl
lemma contrib0_cExp2_649 : contrib0 (cExp 2) (S6.mk 17 0 0 5 0 6) = [] := by rfl
lemma contrib0_cExp2_650 : contrib0 (cExp 2) (S6.mk 17 0 0 5 6 0) = [] := by rfl
lemma contrib0_cExp2_651 : contrib0 (cExp 2) (S6.mk 17 0 0 11 0 0) = [] := by rfl
lemma contrib0_cExp2_652 : contrib0 (cExp 2) (S6.mk 17 0 2 5 2 2) = [] := by rfl
lemma contrib0_cExp2_653 : contrib0 (cExp 2) (S6.mk 17 0 6 5 0 0) = [(S6.mk 13 0 0 0 0 0, (((1 : ℂ) * (6 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ)))))] := by rfl
lemma contrib0_cExp2_654 : contrib0 (cExp 2) (S6.mk 17 1 1 3 5 1) = [] := by rfl
lemma contrib0_cExp2_655 : contrib0 (cExp 2) (S6.mk 17 1 3 3 1 3) = [] := by rfl
lemma contrib0_cExp2_656 : contrib0 (cExp 2) (S6.mk 17 2 0 1 2 6) = [] := by rfl
lemma contrib0_cExp2_657 : contrib0 (cExp 2) (S6.mk 17 2 0 1 8 0) = [] := by rfl
lemma contrib0_cExp2_658 : contrib0 (cExp 2) (S6.mk 17 2 0 7 2 0) = [] := by rfl
lemma contrib0_cExp2_659 : contrib0 (cExp 2) (S6.mk 17 2 2 1 4 2) = [] := by rfl
lemma contrib0_cExp2_660 : contrib0 (cExp 2) (S6.mk 17 2 4 1 0 4) = [] := by rfl
lemma contrib0_cExp2_661 : contrib0 (cExp 2) (S6.mk 17 2 6 1 2 0) = [(S6.mk 10 1 0 1 1 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 13 0 0 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (2 : ℕ))))), (S6.mk 10 1 0 1 1 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ))))), (S6.mk 13 0 0 0 0 0, (((-1) * ((1 / 2 : ℂ) * (3 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_662 : contrib0 (cExp 2) (S6.mk 17 3 1 5 1 1) = [] := by rfl
lemma contrib0_cExp2_663 : contrib0 (cExp 2) (S6.mk 17 4 0 3 4 0) = [] := by rfl
lemma contrib0_cExp2_664 : contrib0 (cExp 2) (S6.mk 17 4 2 3 0 2) = [] := by rfl
lemma contrib0_cExp2_665 : contrib0 (cExp 2) (S6.mk 17 5 1 1 3 1) = [] := by rfl
lemma contrib0_cExp2_666 : contrib0 (cExp 2) (S6.mk 17 6 0 5 0 0) = [] := by rfl
lemma contrib0_cExp2_667 : contrib0 (cExp 2) (S6.mk 17 8 0 1 2 0) = [] := by rfl
lemma contrib0_cExp2_668 : contrib0 (cExp 2) (S6.mk 18 0 1 0 4 5) = [] := by rfl
lemma contrib0_cExp2_669 : contrib0 (cExp 2) (S6.mk 18 0 3 0 0 7) = [] := by rfl
lemma contrib0_cExp2_670 : contrib0 (cExp 2) (S6.mk 18 0 3 0 6 1) = [] := by rfl
lemma contrib0_cExp2_671 : contrib0 (cExp 2) (S6.mk 18 0 3 6 0 1) = [] := by rfl
lemma contrib0_cExp2_672 : contrib0 (cExp 2) (S6.mk 18 0 5 0 2 3) = [] := by rfl
lemma contrib0_cExp2_673 : contrib0 (cExp 2) (S6.mk 18 0 9 0 0 1) = [(S6.mk 13 0 0 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 13 0 0 0 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (1 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_674 : contrib0 (cExp 2) (S6.mk 18 1 0 4 1 4) = [] := by rfl
lemma contrib0_cExp2_675 : contrib0 (cExp 2) (S6.mk 18 1 2 4 3 0) = [] := by rfl
lemma contrib0_cExp2_676 : contrib0 (cExp 2) (S6.mk 18 2 1 2 0 5) = [] := by rfl
lemma contrib0_cExp2_677 : contrib0 (cExp 2) (S6.mk 18 2 3 2 2 1) = [] := by rfl
lemma contrib0_cExp2_678 : contrib0 (cExp 2) (S6.mk 18 3 0 0 3 4) = [] := by rfl
lemma contrib0_cExp2_679 : contrib0 (cExp 2) (S6.mk 18 3 2 0 5 0) = [] := by rfl
lemma contrib0_cExp2_680 : contrib0 (cExp 2) (S6.mk 18 3 4 0 1 2) = [] := by rfl
lemma contrib0_cExp2_681 : contrib0 (cExp 2) (S6.mk 18 5 2 2 1 0) = [] := by rfl
lemma contrib0_cExp2_682 : contrib0 (cExp 2) (S6.mk 18 6 3 0 0 1) = [] := by rfl
lemma contrib0_cExp2_683 : contrib0 (cExp 2) (S6.mk 19 0 0 1 0 8) = [] := by rfl
lemma contrib0_cExp2_684 : contrib0 (cExp 2) (S6.mk 19 0 0 1 6 2) = [] := by rfl
lemma contrib0_cExp2_685 : contrib0 (cExp 2) (S6.mk 19 0 0 7 0 2) = [] := by rfl
lemma contrib0_cExp2_686 : contrib0 (cExp 2) (S6.mk 19 0 2 1 2 4) = [] := by rfl
lemma contrib0_cExp2_687 : contrib0 (cExp 2) (S6.mk 19 0 4 1 4 0) = [] := by rfl
lemma contrib0_cExp2_688 : contrib0 (cExp 2) (S6.mk 19 0 6 1 0 2) = [] := by rfl
lemma contrib0_cExp2_689 : contrib0 (cExp 2) (S6.mk 19 2 0 3 2 2) = [] := by rfl
lemma contrib0_cExp2_690 : contrib0 (cExp 2) (S6.mk 19 2 4 3 0 0) = [] := by rfl
lemma contrib0_cExp2_691 : contrib0 (cExp 2) (S6.mk 19 3 1 1 1 3) = [] := by rfl
lemma contrib0_cExp2_692 : contrib0 (cExp 2) (S6.mk 19 6 0 1 0 2) = [] := by rfl
lemma contrib0_cExp2_693 : contrib0 (cExp 2) (S6.mk 20 0 1 2 4 1) = [] := by rfl
lemma contrib0_cExp2_694 : contrib0 (cExp 2) (S6.mk 20 0 3 2 0 3) = [] := by rfl
lemma contrib0_cExp2_695 : contrib0 (cExp 2) (S6.mk 20 1 0 0 1 6) = [] := by rfl
lemma contrib0_cExp2_696 : contrib0 (cExp 2) (S6.mk 20 1 0 0 7 0) = [] := by rfl
lemma contrib0_cExp2_697 : contrib0 (cExp 2) (S6.mk 20 1 0 6 1 0) = [] := by rfl
lemma contrib0_cExp2_698 : contrib0 (cExp 2) (S6.mk 20 1 2 0 3 2) = [] := by rfl
lemma contrib0_cExp2_699 : contrib0 (cExp 2) (S6.mk 20 1 6 0 1 0) = [(S6.mk 13 0 0 0 0 0, (((1 / 2 : ℂ) * (1 : ℕ)) * ((1 : ℂ) * (((1 : ℂ) * (6 : ℕ)) * (5 : ℕ))))), (S6.mk 13 0 0 0 0 0, (((-1) * ((1 : ℂ) * (6 : ℕ))) * ((1 : ℂ) * (((1 / 2 : ℂ) * (3 : ℕ)) * (1 : ℕ)))))] := by rfl
lemma contrib0_cExp2_700 : contrib0 (cExp 2) (S6.mk 20 2 1 4 0 1) = [] := by rfl
lemma contrib0_cExp2_701 : contrib0 (cExp 2) (S6.mk 20 3 0 2 3 0) = [] := by rfl
lemma contrib0_cExp2_702 : contrib0 (cExp 2) (S6.mk 20 4 1 0 2 1) = [] := by rfl
lemma contrib0_cExp2_703 : contrib0 (cExp 2) (S6.mk 20 7 0 0 1 0) = [] := by rfl
lemma contrib0_cExp2_704 : contrib0 (cExp 2) (S6.mk 21 0 0 3 0 4) = [] := by rfl
lemma contrib0_cExp2_705 : contrib0 (cExp 2) (S6.mk 21 0 2 3 2 0) = [] := by rfl
lemma contrib0_cExp2_706 : contrib0 (cExp 2) (S6.mk 21 1 3 1 1 1) = [] := by rfl
lemma contrib0_cExp2_707 : contrib0 (cExp 2) (S6.mk 21 4 2 1 0 0) = [] := by rfl
lemma contrib0_cExp2_708 : contrib0 (cExp 2) (S6.mk 22 1 0 2 1 2) = [] := by rfl
lemma contrib0_cExp2_709 : contrib0 (cExp 2) (S6.mk 22 2 1 0 0 3) = [] := by rfl
lemma contrib0_cExp2_710 : contrib0 (cExp 2) (S6.mk 23 0 0 5 0 0) = [] := by rfl
lemma contrib0_cExp2_711 : contrib0 (cExp 2) (S6.mk 23 2 0 1 2 0) = [] := by rfl
lemma contrib0_cExp2_712 : contrib0 (cExp 2) (S6.mk 24 0 3 0 0 1) = [] := by rfl
lemma contrib0_cExp2_713 : contrib0 (cExp 2) (S6.mk 25 0 0 1 0 2) = [] := by rfl
lemma contrib0_cExp2_714 : contrib0 (cExp 2) (S6.mk 26 1 0 0 1 0) = [] := by rfl

end HodgeComputer.CycleQ2
